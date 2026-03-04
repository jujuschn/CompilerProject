open Ll
open Llutil
open Ast

(* in this project, Chat-GPT 5.1 was used for some debugging *)

type elt = 
  | L of Ll.lbl             (* block labels *)
  | I of uid * Ll.insn      (* instruction *)
  | T of Ll.terminator      (* block terminators *)
  | G of gid * Ll.gdecl     (* hoisted globals (usually strings) *)
  | E of uid * Ll.insn      (* hoisted entry block instructions *)

type stream = elt list
let ( >@ ) x y = y @ x
let ( >:: ) x y = y :: x
let lift : (uid * insn) list -> stream = List.rev_map (fun (x,i) -> I (x,i))

(* Build a CFG and collection of global variable definitions from a stream *)
let cfg_of_stream (code:stream) : Ll.cfg * (Ll.gid * Ll.gdecl) list  =
    let gs, einsns, insns, term_opt, blks = List.fold_left
      (fun (gs, einsns, insns, term_opt, blks) e ->
        match e with
        | L l ->
           begin match term_opt with
           | None -> 
              if (List.length insns) = 0 then (gs, einsns, [], None, blks)
              else failwith @@ Printf.sprintf "build_cfg: block labeled %s has\
                                               no terminator" l
           | Some term ->
              (gs, einsns, [], None, (l, {insns; term})::blks)
           end
        | T t  -> (gs, einsns, [], Some (Llutil.Parsing.gensym "tmn", t), blks)
        | I (uid,insn)  -> (gs, einsns, (uid,insn)::insns, term_opt, blks)
        | G (gid,gdecl) ->  ((gid,gdecl)::gs, einsns, insns, term_opt, blks)
        | E (uid,i) -> (gs, (uid, i)::einsns, insns, term_opt, blks)
      ) ([], [], [], None, []) code
    in
    match term_opt with
    | None -> failwith "build_cfg: entry block has no terminator" 
    | Some term -> 
       let insns = einsns @ insns in
       ({insns; term}, blks), gs


(* compilation contexts ----------------------------------------------------- *)

module Ctxt = struct

  type t = (Ast.id * (Ll.ty * Ll.operand)) list
  let empty = []

  (* Add a binding to the context *)
  let add (c:t) (id:id) (bnd:Ll.ty * Ll.operand) : t = (id,bnd)::c

  (* Lookup a binding in the context *)
  let lookup (id:Ast.id) (c:t) : Ll.ty * Ll.operand =
    List.assoc id c

  (* Lookup a function, fail otherwise *)
  let lookup_function (id:Ast.id) (c:t) : Ll.ty * Ll.operand =
    match List.assoc id c with
    | Ptr (Fun (args, ret)), g -> Ptr (Fun (args, ret)), g
    | _ -> failwith @@ id ^ " not bound to a function"

  let lookup_function_option (id:Ast.id) (c:t) : (Ll.ty * Ll.operand) option =
    try Some (lookup_function id c) with _ -> None
  
end


let rec cmp_ty : Ast.ty -> Ll.ty = function
  | Ast.TBool  -> I1
  | Ast.TInt   -> I64
  | Ast.TRef r -> Ptr (cmp_rty r)

and cmp_rty : Ast.rty -> Ll.ty = function
  | Ast.RString  -> I8
  | Ast.RArray u -> Struct [I64; Array(0, cmp_ty u)]
  | Ast.RFun (ts, t) -> 
      let args, ret = cmp_fty (ts, t) in
      Fun (args, ret)

and cmp_ret_ty : Ast.ret_ty -> Ll.ty = function
  | Ast.RetVoid  -> Void
  | Ast.RetVal t -> cmp_ty t

and cmp_fty (ts, r) : Ll.fty =
  List.map cmp_ty ts, cmp_ret_ty r


let typ_of_binop : Ast.binop -> Ast.ty * Ast.ty * Ast.ty = function
  | Add | Mul | Sub | Shl | Shr | Sar | IAnd | IOr -> (TInt, TInt, TInt)
  | Eq | Neq | Lt | Lte | Gt | Gte -> (TInt, TInt, TBool)
  | And | Or -> (TBool, TBool, TBool)

let typ_of_unop : Ast.unop -> Ast.ty * Ast.ty = function
  | Neg | Bitnot -> (TInt, TInt)
  | Lognot       -> (TBool, TBool)


let gensym : string -> string =
  let c = ref 0 in
  fun (s:string) -> incr c; Printf.sprintf "_%s%d" s (!c)


let size_oat_ty (t : Ast.ty) = 8L

let oat_alloc_array (t:Ast.ty) (size:Ll.operand) : Ll.ty * operand * stream =
  let ans_id, arr_id = gensym "array", gensym "raw_array" in
  let ans_ty = cmp_ty @@ TRef (RArray t) in
  let arr_ty = Ptr I64 in
  ans_ty, Id ans_id, lift
    [ arr_id, Call(arr_ty, Gid "oat_alloc_array", [I64, size])
    ; ans_id, Bitcast(arr_ty, Id arr_id, ans_ty) ]


let int_of_bool = function | true -> 1L | _ -> 0L 
(*----*)

(*------*)
let rec cmp_exp (c:Ctxt.t) (exp:Ast.exp node) : Ll.ty * Ll.operand * stream =
  match exp.elt with
  | CNull rty ->  (Ptr (cmp_rty rty), Null, [])
  | CBool b ->  (I1, Const (int_of_bool b), [])
  | CInt i ->  (I64, Const i, [])
  | CStr str ->
    let char_arr = Array(String.length str + 1, I8) in
    let str_gid = gensym "char_arr" in
    let ptr     = gensym "str_ptr" in
    let global_dec = G(str_gid, (char_arr, GString str)) in 
    let dial_in = [Const 0L; Const 0L] in 
    let gep = I(ptr, Gep(Ptr char_arr, Gid str_gid, dial_in)) in 

    let stream = 
      [global_dec]
      >@ [gep ]
    in
    (Ptr I8, Id ptr, stream)


  | Id id ->
      let ll_ty, ll_op = Ctxt.lookup id c in

      (match ll_ty with
      | Ptr (Fun _) -> (ll_ty, ll_op, [])
      | Ptr inner_ty ->
        let uid = gensym "load" in
        let load_stream = [I(uid, Load(ll_ty, ll_op))] in
        (inner_ty, Id uid, load_stream)
      | _ -> (ll_ty, ll_op, []))

  | Index (exp_node_1, exp_node_2) ->
    let arr_ty, arr_op, arr_stream = cmp_exp c exp_node_1 in
    let idx_ty, idx_op, idx_stream = cmp_exp c exp_node_2 in
    let elem_ty =
      match arr_ty with
      | Ptr (Struct [I64; Array (_, ty)]) -> ty
      | Ptr (Struct [I64; Namedt _]) ->
        failwith "Named array types not supported in Index"
      | _ -> failwith "Index on non-array type"
    in
    let gep_uid = gensym "idx_ptr" in
    let load_uid = gensym "load" in
    let gep_stream =
      [I(gep_uid, Gep(arr_ty, arr_op, [Const 0L; Const 1L; idx_op]))]
    in
    let load_stream =
      [I(load_uid, Load(Ptr elem_ty, Id gep_uid))]
    in
    (elem_ty, Id load_uid, arr_stream >@ idx_stream >@ gep_stream >@ load_stream)




  | Call (fn_exp, arg_exps) ->
      (* compile callee *)
      let fn_ty, fn_op, fn_stream = cmp_exp c fn_exp in
      let (formal_arg_tys, ret_llty) =
        match fn_ty with
        | Ptr (Fun (ats, rt)) -> (ats, rt)
        | _ -> failwith "Call: callee is not a function pointer"
      in

      (* compile actual args *)
      let args_rev, args_stream =
        List.fold_left
          (fun (acc_args, acc_stream) ae ->
              let aty, aop, astream = cmp_exp c ae in
              ((aty, aop) :: acc_args, acc_stream @ astream))
          ([], []) arg_exps
      in
      let args = List.rev args_rev in

      (* expressions can't be void-returning *)
      (match ret_llty with
        | Void -> failwith "Call: void function used as an expression"
        | _ ->
          let uid = gensym "call" in
          ( ret_llty
          , Id uid
          , fn_stream >@ args_stream >@ lift [ uid, Call (ret_llty, fn_op, args) ] ))

  | CArr (ty, exp_node_list) ->
    let len = List.length exp_node_list in
    let size_op = Const (Int64.of_int len) in
    let arr_ty, arr_op, alloc_stream = oat_alloc_array ty size_op in
    let elem_ty = cmp_ty ty in
    let init_stream, _ =
      List.fold_left
        (fun (stream_acc, idx) elt ->
          let _, value_op, value_stream = cmp_exp c elt in
          let gep_uid = gensym "elt_ptr" in
          let store_uid = gensym "store" in
          let gep_stream =
            [I(gep_uid, Gep(arr_ty, arr_op, [Const 0L; Const 1L; Const (Int64.of_int idx)]))]
          in
          let store_stream =
            [I(store_uid, Store(elem_ty, value_op, Id gep_uid))]
          in
          (stream_acc >@ value_stream >@ gep_stream >@ store_stream, idx + 1))
        (alloc_stream, 0) exp_node_list
    in
    (arr_ty, arr_op, init_stream)   

  | NewArr (ty, exp_node) ->
    let _, size_op, size_stream = cmp_exp c exp_node in
    let arr_ty, arr_op, alloc_stream = oat_alloc_array ty size_op in
    (arr_ty, arr_op, size_stream >@ alloc_stream) (* maybe @ instead of >@ *)
  | Bop (bin_op, e1, e2) ->  cmp_binop c bin_op e1 e2 
  | Uop (un_op, e) ->  cmp_unop c un_op e
and cmp_binop (c:Ctxt.t) (bin_op:binop) (e1:Ast.exp node) (e2:Ast.exp node) : Ll.ty * Ll.operand * stream =
   match bin_op with
   (* Arithmetic and bitwise integer operations: return i64 *)
   | Add | Sub | Mul | Shl | Shr | Sar | IAnd | IOr ->
       let _, e1_op, e1_stream = cmp_exp c e1 in
       let _, e2_op, e2_stream = cmp_exp c e2 in
       let res = gensym "binop" in
       let ll_bop = match bin_op with
         | Add  -> Ll.Add
         | Sub  -> Ll.Sub
         | Mul  -> Ll.Mul
         | Shl  -> Ll.Shl
         | Shr  -> Ll.Lshr
         | Sar  -> Ll.Ashr
         | IAnd -> Ll.And
         | IOr  -> Ll.Or
         | _ -> failwith "unreachable"
       in
       I64, Id res, (e1_stream >@ e2_stream >@ lift [ res, Binop (ll_bop, I64, e1_op, e2_op) ])
   (* Comparisons: return i1 using Icmp *)
   | Eq | Neq | Lt | Lte | Gt | Gte ->
       let _, e1_op, e1_stream = cmp_exp c e1 in
       let _, e2_op, e2_stream = cmp_exp c e2 in
       let res = gensym "icmp" in
       let cnd = match bin_op with
         | Eq  -> Ll.Eq
         | Neq -> Ll.Ne
         | Lt  -> Ll.Slt
         | Lte -> Ll.Sle
         | Gt  -> Ll.Sgt
         | Gte -> Ll.Sge
         | _ -> failwith "unreachable"
       in
       I1, Id res, (e1_stream >@ e2_stream >@ lift [ res, Icmp (cnd, I64, e1_op, e2_op) ])
   (* Logical boolean ops (non short-circuit): use i1 And/Or *)
   | And | Or ->
       let _, e1_op, e1_stream = cmp_exp c e1 in
       let _, e2_op, e2_stream = cmp_exp c e2 in
       let res = gensym "boolop" in
       let ll_bop = match bin_op with
         | And -> Ll.And
         | Or  -> Ll.Or
         | _ -> failwith "unreachable"
       in
       I1, Id res, (e1_stream >@ e2_stream >@ lift [ res, Binop (ll_bop, I1, e1_op, e2_op) ])
and cmp_unop (c:Ctxt.t) (un_op:unop) (e:Ast.exp node) : Ll.ty * Ll.operand * stream =
  match un_op with
  | Neg ->
      let _, e_op, e_stream = cmp_exp c e in
      let res = gensym "neg" in
      I64, Id res, (e_stream >@ lift [ res, Binop (Sub, I64, Const 0L, e_op) ])
  | Lognot ->
      let _, e_op, e_stream = cmp_exp c e in
      let res = gensym "lnot" in
      I1, Id res, (e_stream >@ lift [ res, Binop (Ll.Xor, I1, e_op, Const 1L) ])
  | Bitnot ->
      let _, e_op, e_stream = cmp_exp c e in
      let res = gensym "bnot" in
      I64, Id res, (e_stream >@ lift [ res, Binop (Ll.Xor, I64, e_op, Const (-1L)) ])



let cmp_lhs (c:Ctxt.t) (exp:Ast.exp node) : Ll.ty * Ll.operand * stream  =
  (* we want to grab the pointer, 
    the lhs_exp is either a Ast.Id or Ast.Index 
    lookup → Ll.ty * Ll.operand
  *)
  match exp.elt with 
  | Id id -> (* if lhs is just a variable, we simply return the ll_ty and operator *)
    let ll_ty, ll_op = Ctxt.lookup id c in 
    ll_ty, ll_op, []

  | Index (ret_arr_exp, idx) -> (* else we return the elem type of array and gep_ptr*)
    let ll_structure_ty, ll_structure_op, structure_stream = cmp_exp c ret_arr_exp in 
    let       ll_idx_ty,       ll_idx_op,       idx_stream = cmp_exp c       idx in 
    (* extract type of arr elems : 
    ll_structure_ty of form: @v1 = global %var1 { i64 0, i64* @gint }
    → Ptr( Struct [I64; Array(len, arr_type )])
    *)
    let Ptr( Struct [I64; Array(_, arr_ty )]) = ll_structure_ty in 
    let dial_in = [Const 0L; Const 1L ] in   (* into struct, skip first I64*)
    let uid = gensym "idx_ptr" in 
    let gep_stream = [I(uid, Gep(ll_structure_ty, ll_structure_op, dial_in @ [ll_idx_op]) )] in 
    let stream = 
      structure_stream 
      >@ idx_stream 
      >@ gep_stream 
    in 
    (* return type, uid, insns *)
    (arr_ty, Id uid, stream)

let rec cmp_stmt (c:Ctxt.t) (rt:Ll.ty) (stmt:Ast.stmt node) : Ctxt.t * stream =
  match stmt.elt with
  | Assn(exp_lhs, exp) -> 
    let loc_ty, loc_op, loc_stream = cmp_lhs c exp_lhs in 
    let val_ty, val_op, val_stream = cmp_exp c exp in 
    let uid = gensym "uid" in 
    let store_to_stack_stream = [I(uid, Store(val_ty, val_op, loc_op))] in 
    c, loc_stream >@ val_stream >@ store_to_stack_stream
    (* ----- *)
  | Decl(id, exp) ->  
    (* ptr ← alloca(ll_type)
       store ll_type ll_operand(value to be stored) ll_operand (location by uid) 

       update context to hold pointer to value 
    *)
    let ll_ty, ll_op, exp_steam = cmp_exp c exp in 
    let ptr = gensym "ptr" in 
    let store = gensym "store_val" in 
    let upd_ctxt = Ctxt.add c id (Ptr(ll_ty), Id ptr) in (* map OAT var to LLVM operand *)
    let stream = 
      [E(  ptr, Alloca(ll_ty))] (* allocate space in entry block *)
      @ exp_steam               (* exp insns *)
      @ [I(store, Store(ll_ty, ll_op, Id ptr))] in(* store ll_op into the ptr location *)   
    upd_ctxt, stream
  | Ret(exp_opt) -> 
    (match exp_opt with 
    | Some exp -> 
      let ll_ty, ll_op, exp_stream = cmp_exp c exp in 
      c, T(Ll.Ret(ll_ty, Some ll_op))::exp_stream
    | None -> c, [T(Ll.Ret(Void, None))]
    )
  | If(truth_exp, if_stmt_lst, else_stmt_lst) -> 
    (* evaluate truth statement *)
    let ll_ty, ll_truth, eval_stream = cmp_exp c truth_exp in 
    (* if else block content *)
    let half_ctxt,   if_stream = cmp_block         c rt if_stmt_lst in 
    let full_ctxt, else_stream = cmp_block half_ctxt rt else_stmt_lst in 
    (* move to if / else using LL.Cbr *)
    let   if_lbl = gensym   "if" in 
    let else_lbl = gensym "else" in
    let done_lbl = gensym "if_else_done" in 

    let stream = 
      eval_stream
      >@ [T(Cbr(ll_truth, if_lbl, else_lbl))]

      >@ [L(if_lbl)]
      >@ if_stream
      >@ [T(Br(done_lbl))]

      >@ [L(else_lbl)]
      >@ else_stream
      >@ ([T(Br(done_lbl))]

      >@ [L(done_lbl)])
    in
    full_ctxt, stream


  | While (truth_exp, stmt_lst) -> 
    (* evaluate truth statement *)
    let ll_ty, ll_truth, eval_stream = cmp_exp  c truth_exp in
    (* stmt block *)
    let stmt_ctxt, stmt_stream       = cmp_block c rt stmt_lst  in 

    let eval_lbl = gensym "while_eval" in 
    let end_loop_lbl = gensym "end_while_loop" in 
    let stmt_lbl = gensym "run_while" in 

    let stream = 
      [T(Br(eval_lbl))]
      >@ [L(eval_lbl)]
      >@ eval_stream
      >@ [T(Cbr(ll_truth, stmt_lbl, end_loop_lbl))]
      >@ [L(stmt_lbl)]
      >@ stmt_stream
      >@ [T(Br(eval_lbl))]
      >@ [L(end_loop_lbl)]
    in 
    stmt_ctxt, stream                            

  | For (vdecl_lst, truth_exp_opt, mod_vars_stmt_option, body_stmt_lst) -> (* just put  into whileloop *)
    let vdecl_stmts = List.map (fun v -> (no_loc (Decl(v)))) vdecl_lst in 
    let truth_exp =  (match truth_exp_opt with 
                      | Some truth -> truth 
                      | _          -> no_loc (CBool(true))) in  
    let mod_stmt_lst = match mod_vars_stmt_option with 
                   | Some stmt -> [stmt] 
                   | _ -> []  in 
    let while_loop  = While (truth_exp, mod_stmt_lst >@ body_stmt_lst ) in 
    let upd_ctxt, stream = cmp_block c rt (vdecl_stmts @ [no_loc while_loop]) in 
    upd_ctxt, stream
    

  | SCall (f_name_exp, arg_exp_lst) -> 
    let uid = gensym "f_eval" in 
    let f_name            = match f_name_exp.elt                       with | Id id -> id                       | _ -> failwith "SCall: function name is not an id????"          in 
    let ll_f_ty, ll_f_op  = match Ctxt.lookup_function_option f_name c with | Some x -> x                       | _ -> failwith "SCall: function not found"                      in 
    let ll_f_ret_ty       = match ll_f_ty                              with | Ptr(Fun (args, ret_ty)) -> ret_ty | _ -> failwith "SCall: f_name_exp is not a function descriptor" in 
    let f_args, f_arg_stream = List.fold_left (fun (ll_tys_and_ops, acc_stream) arg_exp -> 
                                                  let ty, op, stream = cmp_exp c arg_exp in 
                                                  (ll_tys_and_ops @ [(ty,op)], acc_stream >@ stream)) ([],[]) arg_exp_lst in 
    let call_stream = [I(uid, Call(ll_f_ret_ty, ll_f_op, f_args))] in 
    let stream =
      f_arg_stream
      >@ call_stream
    in 
    c, stream
  | _ -> failwith "massima meine eier"



(* Compile a series of statements *)
and cmp_block (c:Ctxt.t) (rt:Ll.ty) (stmts:Ast.block) : Ctxt.t * stream =
  List.fold_left (fun (c, code) s -> 
      let c, stmt_code = cmp_stmt c rt s in
      c, code >@ stmt_code
    ) (c,[]) stmts




let cmp_function_ctxt (c:Ctxt.t) (p:Ast.prog) : Ctxt.t =
    List.fold_left (fun c -> function
      | Ast.Gfdecl { elt={ frtyp; fname; args } } ->
         let ft = TRef (RFun (List.map fst args, frtyp)) in
         Ctxt.add c fname (cmp_ty ft, Gid fname)
      | _ -> c
    ) c p 
(* done, Ptr(Ptr)*)
let cmp_global_ctxt (c:Ctxt.t) (p:Ast.prog) : Ctxt.t =
  let comp_exp_to_ty : Ast.exp -> Ll.ty = function 
    | CNull rty     -> Ptr(Ptr(cmp_rty rty))   
    | CBool b       -> Ptr I1
    | CStr str      -> Ptr(Ptr I8)
    | CInt i        -> Ptr I64  
    | CArr (arr_ty, lst) -> Ptr(Ptr(Struct [I64; Array (0, cmp_ty arr_ty)])) (* maybe ptr ptr ???*)
  in 
  p 
  (* filter and unwrap gdecl *)
  |> List.filter_map (fun decl ->     
                        match decl with 
                        | Gvdecl gdecl -> Some gdecl.elt
                        | _ -> None 
                      )
  (* add each gdecl to the ctxt using Ctxt.add function*)
  |> List.fold_left (fun ctxt gd -> Ctxt.add ctxt gd.name (comp_exp_to_ty gd.init.elt , Ll.Gid gd.name)) c
(* done, reordered*)
let cmp_fdecl (c:Ctxt.t) (f:Ast.fdecl node) : Ll.fdecl * (Ll.gid * Ll.gdecl) list =
  (* list of argument types *)
  let f_ty    = (List.map (fun (t,_) -> cmp_ty t)  f.elt.args, cmp_ret_ty f.elt.frtyp) in 
  (* list of argument identifiers*)
  let f_param = List.map (fun (_,id) -> id) f.elt.args in 

  let ctxt_w_args, args_to_stack_stream = List.fold_left 
                                          (fun (ctxt, insns) (t, id) -> 
                                            let arg_ty = cmp_ty t in 
                                            let uid = gensym id in 
                                            let upd_ctxt = Ctxt.add ctxt (id) (Ptr (arg_ty), Ll.Id uid) in 
                                            let add_to_stack = [I(uid, Ll.Alloca(arg_ty))] (* create stack pointer *)
                                                               >@ [I(uid, Ll.Store(arg_ty, Id id, Id uid))] in (* store variable named id at the stack_pointer that uid maps to*)
                                            let upd_isns = insns >@ add_to_stack in 
                                            (upd_ctxt, upd_isns)) 
                                          (c, []) f.elt.args in 
  let _, body_stream = cmp_block ctxt_w_args (cmp_ret_ty f.elt.frtyp) f.elt.body in 
  let f_cfg, gdecl_maps = cfg_of_stream (args_to_stack_stream >@ body_stream) in  
  let fdecl = {f_ty=f_ty;
               f_param=f_param;
               f_cfg=f_cfg} in 
  fdecl,gdecl_maps 


  
(* done, arr confusing asf*)
let rec cmp_gexp (c:Ctxt.t) (e:Ast.exp node) : Ll.gdecl * (Ll.gid * Ll.gdecl) list =
  match e.elt with
  | CNull ty -> 
    ((Ptr(cmp_rty ty), GNull), [])

  | CBool b -> 
    ((I1, GInt (int_of_bool b)), [])

  | CInt i -> 
    ((I64, GInt i), [])


  | CStr str -> 
    let uid = gensym "string" in 
    let arr_ty = Array((String.length str) + 1, I8) in 
    let cast = GBitcast(Ptr(arr_ty), GGid uid, Ptr(I8)) in 
    let decl = Ptr(I8), cast in 
    decl, [(uid, (arr_ty, GString str))]
  | CArr (ty, args) -> 
    let process_args = List.fold_left (fun (vals, globs) arg-> 
                                        let value, more_globals = cmp_gexp c arg in 
                                        (vals @ [value], globs @ more_globals)) ([], []) in 
    let glob_arr_ptr = Ptr( Ll.Struct [I64; Array (0, cmp_ty ty)]) in (* our specific array structure is passed as a pointer to struct *)
    let stat_arr_ty = Ll.Struct [I64; Array(List.length args, cmp_ty ty)] in 
    let vals, globs = process_args args in 
    let gid = gensym "static_arr" in 
    let array_gdecl = gid, (stat_arr_ty, GStruct [I64, GInt (List.length args |> Int64.of_int);
                                                  Array(List.length args, cmp_ty ty), GArray(vals)]) in 
    let array_ptr_gdecl = glob_arr_ptr, GBitcast(Ptr(stat_arr_ty), GGid(gid), glob_arr_ptr) in 
    array_ptr_gdecl, globs >@ [array_gdecl]  


  | _ -> failwith 
    "lek mein ei "

(* Oat internals function context ------------------------------------------- *)
let internals = [
    "oat_alloc_array",         Ll.Fun ([I64], Ptr I64)
  ]

(* Oat builtin function context --------------------------------------------- *)
let builtins =
  [ "array_of_string",  cmp_rty @@ RFun ([TRef RString], RetVal (TRef(RArray TInt)))
  ; "string_of_array",  cmp_rty @@ RFun ([TRef(RArray TInt)], RetVal (TRef RString))
  ; "length_of_string", cmp_rty @@ RFun ([TRef RString],  RetVal TInt)
  ; "string_of_int",    cmp_rty @@ RFun ([TInt],  RetVal (TRef RString))
  ; "string_cat",       cmp_rty @@ RFun ([TRef RString; TRef RString], RetVal (TRef RString))
  ; "print_string",     cmp_rty @@ RFun ([TRef RString],  RetVoid)
  ; "print_int",        cmp_rty @@ RFun ([TInt],  RetVoid)
  ; "print_bool",       cmp_rty @@ RFun ([TBool], RetVoid)
  ]

(* Compile a OAT program to LLVMlite *)
let cmp_prog (p:Ast.prog) : Ll.prog =
  (* add built-in functions to context *)
  let init_ctxt = 
    List.fold_left (fun c (i, t) -> Ctxt.add c i (Ll.Ptr t, Gid i))
      Ctxt.empty builtins
  in
  let fc = cmp_function_ctxt init_ctxt p in

  (* build global variable context *)
  let c = cmp_global_ctxt fc p in

  (* compile functions and global variables *)
  let fdecls, gdecls = 
    List.fold_right (fun d (fs, gs) ->
        match d with
        | Ast.Gvdecl { elt=gd } -> 
           let ll_gd, gs' = cmp_gexp c gd.init in
           (fs, (gd.name, ll_gd)::gs' @ gs)
        | Ast.Gfdecl fd ->
           let fdecl, gs' = cmp_fdecl c fd in
           (fd.elt.fname,fdecl)::fs, gs' @ gs
      ) p ([], [])
  in

  (* gather external declarations *)
  let edecls = internals @ builtins in
  { tdecls = []; gdecls; fdecls; edecls }