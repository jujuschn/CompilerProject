open Ast
open Astlib
open Tctxt

(* Error Reporting ---------------------------------------------------------- *)
(* NOTE: Use type_error to report error messages for ill-typed programs. *)

exception TypeError of string

let type_error (l : 'a node) err = 
  let (_, (s, e), _) = l.loc in
  raise (TypeError (Printf.sprintf "[%d, %d] %s" s e err))


(* initial context: G0 ------------------------------------------------------ *)
(* The Oat types of the Oat built-in functions *)
let builtins =
  [ "array_of_string",  ([TRef RString],  RetVal (TRef(RArray TInt)))
  ; "string_of_array",  ([TRef(RArray TInt)], RetVal (TRef RString))
  ; "length_of_string", ([TRef RString],  RetVal TInt)
  ; "string_of_int",    ([TInt], RetVal (TRef RString))
  ; "string_cat",       ([TRef RString; TRef RString], RetVal (TRef RString))
  ; "print_string",     ([TRef RString],  RetVoid)
  ; "print_int",        ([TInt], RetVoid)
  ; "print_bool",       ([TBool], RetVoid)
  ]

(* binary operation types --------------------------------------------------- *)
let typ_of_binop : Ast.binop -> Ast.ty * Ast.ty * Ast.ty = function
  | Add | Mul | Sub | Shl | Shr | Sar | IAnd | IOr -> (TInt, TInt, TInt)
  | Lt | Lte | Gt | Gte -> (TInt, TInt, TBool)
  | And | Or -> (TBool, TBool, TBool)
  | Eq | Neq -> failwith "typ_of_binop called on polymorphic == or !="

(* unary operation types ---------------------------------------------------- *)
let typ_of_unop : Ast.unop -> Ast.ty * Ast.ty = function
  | Neg | Bitnot -> (TInt, TInt)
  | Lognot       -> (TBool, TBool)

(* subtyping ---------------------------------------------------------------- *)
(* Decides whether H |- t1 <: t2 
    - assumes that H contains the declarations of all the possible struct types

    - you will want to introduce addition (possibly mutually recursive) 
      helper functions to implement the different judgments of the subtyping
      relation. We have included a template for subtype_ref to get you started.
      (Don't forget about OCaml's 'and' keyword.)
*)
let rec subtype (c : Tctxt.t) (t1 : Ast.ty) (t2 : Ast.ty) : bool =
  match t1, t2 with 
  |          TInt,          TInt 
  |         TBool,         TBool -> true
  |     TRef rty1,     TRef rty2 
  |     TRef rty1, TNullRef rty2  
  | TNullRef rty1, TNullRef rty2 -> subtype_ref c rty1 rty2  
  | _ -> false 

(* Decides whether H |-r ref1 <: ref2 *)
and subtype_ref (c : Tctxt.t) (t1 : Ast.rty) (t2 : Ast.rty) : bool =
  match t1, t2 with
  | RString, RString -> true
  | RArray arr_ty1, RArray arr_ty2 -> arr_ty1 = arr_ty2
  | RStruct id1, RStruct id2 -> 
    let s_field1 : Ast.field list = match lookup_struct_option id1 c with | Some s -> s | None -> failwith "kaka, struct S1 not exist" in 
    let s_field2 : Ast.field list = match lookup_struct_option id2 c with | Some s -> s | None -> failwith "kaka, struct S2 not exist" in 
    let rec struct_compare (s1:Ast.field list) (s2:Ast.field list) : bool = 
      match s1, s2 with
      | lst, [] -> true
      | [], lst -> false
      | x::xs, t::ts -> 
        x.fieldName = t.fieldName && x.ftyp = t.ftyp && struct_compare xs ts 
    in
    struct_compare s_field1 s_field2
  | RFun (ty_lst1, rty1), RFun (ty_lst2, rty2) ->
    let sub_ret_type (c : Tctxt.t) (rt1 : Ast.ret_ty) (rt2 : Ast.ret_ty) : bool =
      match rt1, rt2 with
      | RetVoid, RetVoid -> true
      | RetVal t1, RetVal t2 -> subtype c t1 t2
      | _ -> false
    in
    List.length ty_lst1 = List.length ty_lst2
    && 
    List.fold_left
      (fun b (arg_ty1, arg_ty2) ->
        b && subtype c arg_ty2 arg_ty1)
      true
      (List.combine ty_lst1 ty_lst2)
    && 
    sub_ret_type c rty1 rty2
  | _ -> false
  




(* well-formed types -------------------------------------------------------- *)
(* Implement a (set of) functions that check that types are well formed according
   to the H |- t and related inference rules

    - the function should succeed by returning () if the type is well-formed
      according to the rules

    - the function should fail using the "type_error" helper function if the 
      type is not well-formed

    - l is just an ast node that provides source location information for
      generating error messages (it's only needed for the type_error generation)

    - tc contains the structure definition context
 *)
let rec typecheck_ty (l : 'a Ast.node) (tc : Tctxt.t) (t : Ast.ty) : unit =
  match t with 
  | TBool
  | TInt         -> ()
  | TRef     rty  
  | TNullRef rty -> typecheck_rty l tc rty 
and typecheck_rty (l : 'a Ast.node) (tc : Tctxt.t) (t : Ast.rty) : unit =
  match t with 
    | RString             -> ()
    | RStruct id          -> 
      (
      match Tctxt.lookup_struct_option id tc with 
      | Some s -> () 
      | None -> type_error l "bisdudummm?"
      )
    | RArray arr_ty       -> typecheck_ty l tc arr_ty 
    | RFun (ty_lst, ret_ty) -> 
      List.iter (fun ty -> typecheck_ty l tc ty) ty_lst;
      (match ret_ty with 
          | RetVoid   -> () 
          | RetVal ty -> typecheck_ty l tc ty) 




(* typechecking expressions ------------------------------------------------- *)
(* Typechecks an expression in the typing context c, returns the type of the
   expression.  This function should implement the inference rules given in the
   oad.pdf specification.  There, they are written:

       H; G; L |- exp : t

   See tctxt.ml for the implementation of the context c, which represents the
   four typing contexts: H - for structure definitions G - for global
   identifiers L - for local identifiers

   Returns the (most precise) type for the expression, if it is type correct
   according to the inference rules.

   Uses the type_error function to indicate a (useful!) error message if the
   expression is not type correct.  The exact wording of the error message is
   not important, but the fact that the error is raised, is important.  (Our
   tests also do not check the location information associated with the error.)

   Notes: - Structure values permit the programmer to write the fields in any
   order (compared with the structure definition).  This means that, given the
   declaration struct T { a:int; b:int; c:int } The expression new T {b=3; c=4;
   a=1} is well typed.  (You should sort the fields to compare them.)

*)



let list_take n l =
  let rec aux n acc l =
    match n, l with
    | 0, _ -> List.rev acc
    | _, [] -> List.rev acc
    | n, x :: xs -> aux (n - 1) (x :: acc) xs
  in
  if n <= 0 then []
  else aux n [] l



let rec typecheck_exp (c : Tctxt.t) (e : Ast.exp node) : Ast.ty =
  match e.elt with 
  | CNull rty -> TNullRef rty
  | CBool _   -> TBool
  | CInt  _   -> TInt
  | CStr  _   -> TRef RString
  | Id    id  -> 
    (
    match Tctxt.lookup_option id c with 
    | Some local -> local 
    | None ->  type_error e "exp id: id not found in ctxt"
    )

  | CArr(arr_ty, e_lst) -> 
    let all_array_exps_are_subtypes = 
      (e_lst (* all arr elems must be subtyes of arr_ty *)
      |> List.map (fun exp -> typecheck_exp c exp) (* exp types *)
      |> List.map (fun exp_ty -> subtype c exp_ty arr_ty) (*check if all exp_ty <: arr_ty*)
      |> List.for_all (fun x -> x)) in                        (* true if all are subtypes *)

    if (
      typecheck_ty e c arr_ty = () 
      && all_array_exps_are_subtypes
    ) then (
      TRef (RArray arr_ty) 
    ) else (
      type_error e "omggggg"
    )

  | NewArr (arr_ty, size_exp, id, arr_exp) -> (* ai debugged*)
    (* validate declared element type *)
    ignore (typecheck_ty e c arr_ty);

    (* check size expression is an int *)
    let size_ty = typecheck_exp c size_exp in
    if not (subtype c size_ty TInt) then
      type_error e "exp newarr: size expression must be TInt"
    else
      (* ensure id is not already a local *)
      (match Tctxt.lookup_local_option id c with
       | Some _ -> type_error e "exp newarr: id already exists in local context"
       | None ->
           (* add id to a new context for typechecking the initializer *)
           let c' = Tctxt.add_local c id TInt in
           let init_ty = typecheck_exp c' arr_exp in
           if subtype c init_ty arr_ty then
             TRef (RArray arr_ty)
           else
             type_error e "exp newarr: initializer not subtype of declared element type"
      )

  | Index (arr_exp, idx_exp) -> (* debugged w ai*)
      (* compute each sub-expression's type exactly once *)
      let t_arr = typecheck_exp c arr_exp in
      let t_idx = typecheck_exp c idx_exp in
      (
      match t_arr with
      | TRef (RArray elem_ty) ->
          (* use subtype if your type system supports it; fall back to (=) otherwise *)
          if t_idx = TInt then
            elem_ty
          else
            type_error e ("index: index expression has type but expected TInt")
      | _ -> type_error e "index: left expression is not an array (expected TRef (RArray _))"
      )


  | Length l_exp -> 
    (
    match typecheck_exp c l_exp with
    | TRef (RArray _ ) -> TInt
    | _ -> type_error l_exp "exp length: not an array "
    )
  | CStruct(id, decl_list) -> 
    let fld_lst = 
      (match Tctxt.lookup_struct_option id c with | Some ty -> ty | None -> type_error e "struct id does not map to a struct")in 
    let sorted_decl_id_types = 
      decl_list 
      |> List.map (fun (id, exp) ->  (id, typecheck_exp c exp)) 
      |> List.fast_sort compare in 
    let sorted_ctxt_id_types =
      fld_lst
      |> List.map (fun decl -> (decl.fieldName, decl.ftyp)) 
      |> List.sort compare in
    
    let ctxt_struct_len = 
      List.length sorted_ctxt_id_types in 
    let decl_struct_len = 
      List.length sorted_decl_id_types in 
    let min_len = 
      min ctxt_struct_len decl_struct_len in 
    let crop_combine f lst1 lst2 = (*f: fts or snd *)
      List.combine (List.map f (list_take min_len lst1)) (List.map f (list_take min_len lst2)) in  
    (* fields_same_ids takes min_len lists and compares their ids *)
    let fields_same_ids = List.fold_left (fun b (id1, id2) -> b && id1 = id2) true (crop_combine fst sorted_decl_id_types sorted_ctxt_id_types) in 
    (* check both min_len cropped lists and check if all types are respectively subtypes *)
    let decl_fields_are_subtypes_of_ctxt_fields = List.fold_left (fun b (decl_ty, ctxt_ty) -> b && subtype c decl_ty ctxt_ty ) true (crop_combine snd sorted_decl_id_types sorted_ctxt_id_types) in 
    
    if 
    (
      ctxt_struct_len = decl_struct_len 
      && fields_same_ids
      && decl_fields_are_subtypes_of_ctxt_fields 
    ) 
    then TRef (RStruct id) 
    else type_error e "types in decl and ctxt are not equal" 


  | Proj (exp, id) -> (* debugged with ai*)
      let t = typecheck_exp c exp in
      (
      match t with
      | TRef (RStruct s) ->
          begin match lookup_field_option s id c with
          | Some ty -> ty
          | None ->
              (* more specific message: whether struct missing or field missing *)
              (match lookup_struct_option s c with
              | None ->
                  type_error e (Printf.sprintf "proj: struct %s not found in context" s)
              | Some _ ->
                  type_error e (Printf.sprintf "proj: struct %s has no field %s" s id))
          end
      | _ ->
          type_error e "proj: expression is not a struct reference"
      )

  | Call (f_exp, arg_exps) ->         (* debuggged w ai*)
    let f_ty = typecheck_exp c f_exp in
    (
      match f_ty with
      | TRef (RFun (param_tys, RetVal ret_ty)) ->
          let arg_tys = List.map (typecheck_exp c) arg_exps in
          let param_len = List.length param_tys in
          let arg_len   = List.length arg_tys in
          if param_len <> arg_len then
            type_error e (Printf.sprintf "call: expected %d args but got %d" param_len arg_len)
          else if List.for_all2 (fun arg_ty param_ty -> subtype c arg_ty param_ty) arg_tys param_tys then
            ret_ty
          else
            type_error e "call: argument types are incompatible with parameter types"
      | _ -> type_error e "call: expression is not a function"
    )
    (* (
    match typecheck_exp c f_exp with 
    | TRef(RFun(args_ty, RetVal return_ty )) 
      -> 
        if (
        List.fold_left 
        (* check if f_args <: args_ty *)
        (fun b (arg_ty, f_arg) -> b && subtype c arg_ty (typecheck_exp c f_arg)) 
        true (List.combine args_ty f_args)
        ) then (
          return_ty
        ) else (type_error e "exp Call: args are not subtypes ")
    | _ -> type_error e "exp Call: f_exp does not eval to TRef(RFun ..."
    ) *)
  | Bop(binop, exp1, exp2) -> 
    let eq_neq = 
      (match binop with | Eq | Neq -> true | _ -> false )in 
    if (not (eq_neq)
    ) then (
      let t1, t2, ret = 
        typ_of_binop binop in 
      if (typecheck_exp c exp1 = t1 && typecheck_exp c exp2 = t2
      ) then (
        ret 
      ) else (
        type_error e "idek"
      )
    ) else if ( (* case: '=' or '!=' *)
      (typecheck_exp c exp1) = (typecheck_exp c exp2)
    ) then ( 
      TBool
    ) else (
      type_error e "exp binop: binop types do not match exp1/2 types "
    )

    
  | Uop(unop, exp) -> 
    let t1, ret = typ_of_unop unop in 
    if (typecheck_exp c exp = t1
    ) then (
      ret 
    ) else (
      type_error e "exp unop: unop type does not match exp type "
    )


  | _ -> failwith "exp not recogniced"








(* statements --------------------------------------------------------------- *)

(* Typecheck a statement 
   This function should implement the statement typechecking rules from oat.pdf.  

   Inputs:
    - tc: the type context
    - s: the statement node
    - to_ret: the desired return type (from the function declaration)

   Returns:
     - the new type context (which includes newly declared variables in scope
       after this statement
     - A boolean indicating the return behavior of a statement:
        false:  might not return
        true: definitely returns 

        in the branching statements, both branches must definitely return

        Intuitively: if one of the two branches of a conditional does not 
        contain a return statement, then the entier conditional statement might 
        not return.
  
        looping constructs never definitely return 

   Uses the type_error function to indicate a (useful!) error message if the
   statement is not type correct.  The exact wording of the error message is
   not important, but the fact that the error is raised, is important.  (Our
   tests also do not check the location information associated with the error.)

   - You will probably find it convenient to add a helper function that implements the 
     block typecheck rules.


     let rec typecheck_exp (c : Tctxt.t) (e : Ast.exp node) : Ast.ty =
*)

let rec typecheck_stmt (tc : Tctxt.t) (s:Ast.stmt node) (to_ret:ret_ty) : Tctxt.t * bool =
  let type_of (e : Ast.exp node): Ast.ty = typecheck_exp tc e in 
  match s.elt with 
  | Assn(lhs_exp, exp) -> 
    (* if (id maps to local OR not global) AND NOT (is_global lhs AND is_global) then check if subtype else fail *)
    let conditions = 
      (
      match lhs_exp.elt with 
      | Id lhs_id -> 
        (
        match lookup_local_option lhs_id tc with 
        | Some var -> true 
        | None     -> 
          (
          match lookup_global_option lhs_id tc with 
          | Some TRef (RFun _) -> type_error lhs_exp "global function assignment not possible"
          | Some _ -> 
            (
            match exp.elt with 
            | Id rhs_id -> 
              (
              match lookup_global_option rhs_id tc with 
              | Some _ -> type_error s "stmt assn: lhs and rhs are globals"
              | None -> true (* exp is not a global var*)
              )
            | _ -> true (* exp is not an id *)
            )

          | None -> true (* id is neither a local or global function *)
          )
        ) 
      | _ -> true (* lhs is not an id *)
      ) in 
    if (conditions 
    ) then (
      let lhs_ty = typecheck_exp tc lhs_exp in 
      let exp_ty = typecheck_exp tc exp in 
      if subtype tc exp_ty lhs_ty then 
        tc,false 
      else 
        type_error s "stmt assn: not a subtype"
    ) else (
      type_error s "stmt assn: conditions not met"
    )


  | Decl(id, exp) ->
    let _ = 
      (
      match Tctxt.lookup_local_option id tc with 
      | Some _ -> type_error s "stmt decl: id already exists locally "
      | None -> ()
      ) in 
    let exp_ty = typecheck_exp tc exp in 
    add_local tc id exp_ty, false 
  | Ret ret_exp_opt ->
    let type_of (e : Ast.exp node) : Ast.ty = typecheck_exp tc e in
    (match ret_exp_opt, to_ret with
    | Some ret_exp, RetVal v_ty ->
        let ret_t = type_of ret_exp in
        if subtype tc ret_t v_ty then (tc, true)
        else type_error s "stmt ret: exp_ty not subtype of stmt_ty"
    | None, RetVoid -> (tc, true)
    | None, _ -> type_error s "stmt ret: return value required"
    | _, _ -> type_error s "stmt ret: ideeekkkk")
  | SCall(f_decl_exp, f_arg_exp_lst) ->
    let _ =
      (
      match type_of f_decl_exp with 
      | TRef(RFun(f_decl_arg_ty_lst, RetVoid)) -> 
        let respective_subtypes = 
          (
          List.combine (List.map type_of f_arg_exp_lst) f_decl_arg_ty_lst
          |> List.fold_left (fun b (f_exp_arg_ty, f_decl_arg_ty) -> b && subtype tc f_exp_arg_ty f_decl_arg_ty) true 
          ) in 
        if not respective_subtypes then 
          type_error s "stmt scall: f_arg_exps are not subtypes of decl_types"
        else
          ()  
      | _ -> type_error s "stmt scall: f_decl_exp not of correct type"
      ) in 
    tc, false

  | If(truth_exp, true_stmt_lst, false_stmt_lst) -> 
    let _ = 
      (
      match type_of truth_exp with
      | TBool -> ()
      | _ -> type_error s "stmt if: condition not of type bool "
      ) in 
    if (
      typecheck_blk tc true_stmt_lst to_ret
      && 
      typecheck_blk tc false_stmt_lst to_ret
    ) then (
      tc, true
    ) else (
      tc, false
    )
  
  | Cast(rty1, subtype_id, exp, true_stmt_lst, false_stmt_lst) ->
    let _ = 
      (
      match type_of exp with 
      | TNullRef rty2 -> 
        if ( subtype_ref tc rty2 rty1 
        ) then (
          () 
        ) else (
          type_error s "stmt ifq: not a subtype"
        )
      | _ -> type_error s "stmt ifq: not of type TNullRef"
      ) in 
    let TNullRef rty2 = type_of exp in 
    let upd_tc = add_local tc subtype_id (TRef rty2) in
    if (
      typecheck_blk upd_tc true_stmt_lst to_ret
      && 
      typecheck_blk tc false_stmt_lst to_ret
    ) then (
      tc, true
    ) else (
      tc, false
    )
  | For(vdecls, truth_exp_opt, loop_iter_stmt_opt, body_stmt_lst) ->
    let upd_tc = (* add all vdecls to ctxt *)
      List.fold_left (fun ctxt (id, exp) -> add_local ctxt id (typecheck_exp ctxt exp)) tc vdecls in 
    let _ = (* type check of truth eval *)
      match truth_exp_opt with 
      | Some truth_exp -> 
        if (typecheck_exp upd_tc truth_exp) = TBool then 
          () 
        else 
          type_error s "stmt for: there is a truth_exp but not of type bool"
      | None -> () in 
    let _, iter_stmt_returns = 
      match loop_iter_stmt_opt with 
      | Some loop_iter_stmt -> 
        typecheck_stmt upd_tc loop_iter_stmt to_ret
      | None -> upd_tc, false 
      in 
    let _ = typecheck_blk upd_tc body_stmt_lst to_ret in 
    if iter_stmt_returns then 
      type_error s "stmt for: iterate_stmt returns but shouldnt"
    else
      tc, false 
  
  | While(truth_exp, body_stmt_lst) ->
    let _ = 
      if (typecheck_exp tc truth_exp) = TBool then 
        () 
      else 
        type_error s "stmt while: there is a truth_exp but not of type bool"
      in 
    let _ = 
      typecheck_blk tc body_stmt_lst to_ret in
    tc, false 
    
  


  | _ -> type_error s "mieees bruder" 



and typecheck_blk (tc : Tctxt.t) (stmts:Ast.stmt node list) (to_ret:ret_ty) : bool =
  match stmts with
  | [] -> false 
  | lst -> 
    let front,last = List.rev @@ List.tl @@  List.rev stmts, List.hd @@ List.rev stmts in 
    let upd_ctxt =  
      List.fold_left 
      (fun ctxt stmt ->
        let upd_ctxt, returns = typecheck_stmt ctxt stmt to_ret in
        if returns then
          type_error stmt "typecheck blk: returns in middle of body"
        else 
          upd_ctxt
      ) 
      tc front 
      in
    let _, last_returns = typecheck_stmt upd_ctxt last to_ret in 
    last_returns








(*________________________________________________________________________*)
 

(* struct type declarations ------------------------------------------------- *)
(* Here is an example of how to implement the TYP_TDECLOK rule, which is 
   is needed elswhere in the type system.
 *)

(* Helper function to look for duplicate field names *)
let rec check_dups fs =
  match fs with
  | [] -> false
  | h :: t -> (List.exists (fun x -> x.fieldName = h.fieldName) t) || check_dups t

let typecheck_tdecl (tc : Tctxt.t) id fs  (l : 'a Ast.node) : unit =
  if check_dups fs
  then type_error l ("Repeated fields in " ^ id) 
  else List.iter (fun f -> typecheck_ty l tc f.ftyp) fs

(* function declarations ---------------------------------------------------- *)
(* typecheck a function declaration 
    - extends the local context with the types of the formal parameters to the 
      function
    - typechecks the body of the function (passing in the expected return type
    - checks that the function actually returns
*)

let typecheck_fdecl (tc : Tctxt.t) (f : Ast.fdecl) (l : 'a Ast.node) : unit =
  let upd_tc = List.fold_left (fun ctxt arg -> add_local ctxt (snd arg) (fst arg)) tc f.args in 
  let returns = typecheck_blk upd_tc f.body f.frtyp in 
  if returns then 
    ()
  else
    type_error l "function decl does not return " 
  
(* creating the typchecking context ----------------------------------------- *)

(* The following functions correspond to the
   judgments that create the global typechecking context.

   create_struct_ctxt: - adds all the struct types to the struct 'H'
   context (checking to see that there are no duplicate fields

     H |-s prog ==> H'


   create_function_ctxt: - adds the the function identifiers and their
   types to the 'G' context (ensuring that there are no redeclared
   function identifiers)

     H ; G1 |-f prog ==> G2


   create_global_ctxt: - typechecks the global initializers and adds
   their identifiers to the 'G' global context

     H ; G1 |-g prog ==> G2    


   NOTE: global initializers may mention function identifiers as
   constants, but can't mention other global values *)

let create_struct_ctxt (p:Ast.prog) : Tctxt.t =
  List.fold_left
  (fun ctxt decl -> 
    match decl with
    | Gtdecl gdecl -> 
      (
        let id, field_lst = gdecl.elt in 
        match lookup_struct_option id ctxt with 
        | Some s -> type_error (no_loc id) "create_struct_ctxt: dupl struct "
        | None   -> add_struct ctxt id field_lst 
      )
    | _ -> ctxt
  ) (Tctxt.empty) p

let create_function_ctxt (tc:Tctxt.t) (p:Ast.prog) : Tctxt.t =
  let add_build_ins contxt = 
    List.fold_left 
    (
      fun ctxt (fname, (arg_ty_lst, ret_ty)) ->
        let f_ty = TRef(RFun(arg_ty_lst, ret_ty)) in 
        add_global ctxt fname f_ty
    ) contxt builtins
    in
  let add_fdecls_from_p contxt = 
    List.fold_left
    (
    fun ctxt decl -> 
    match decl with
    | Gfdecl fdecl -> 
      (
        let arg_ty_lst = List.map fst fdecl.elt.args in 
        let ret_ty = fdecl.elt.frtyp in 
        let f_ty = TRef( RFun(arg_ty_lst, ret_ty)) in 
        match lookup_global_option fdecl.elt.fname ctxt with 
        | Some s -> type_error (no_loc s) "create_function_ctxt: dupl f "
        | None   -> add_global ctxt fdecl.elt.fname f_ty  
      )
    | _ -> ctxt
    ) 
    contxt p in 

  tc 
  |> add_build_ins
  |> add_fdecls_from_p
    
  

let create_global_ctxt (tc:Tctxt.t) (p:Ast.prog) : Tctxt.t =
  List.fold_left
  (fun ctxt decl -> 
    match decl with
    | Gvdecl gdecl -> 
      (
        let id, init_exp = gdecl.elt.name, gdecl.elt.init in 
        match lookup_global_option id ctxt with 
        | Some s -> type_error (no_loc id) "create_global_ctxt: dupl glob var "
        | None   -> add_global ctxt id (typecheck_exp tc init_exp) 
      )
    | _ -> ctxt
  ) tc p




(* This function implements the |- prog and the H ; G |- prog 
   rules of the oat.pdf specification.   
*)
let typecheck_program (p:Ast.prog) : unit =
  let sc = create_struct_ctxt p in
  let fc = create_function_ctxt sc p in
  let tc = create_global_ctxt fc p in
  List.iter (fun p -> 
    match p with
    | Gfdecl ({elt=f} as l) -> typecheck_fdecl tc f l
    | Gtdecl ({elt=(id, fs)} as l) -> typecheck_tdecl tc id fs l 
    | _ -> ()) p

