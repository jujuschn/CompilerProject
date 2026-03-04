(* ll ir compilation -------------------------------------------------------- *)

open Ll
open X86

(* Overview ----------------------------------------------------------------- *)

(* We suggest that you spend some time understanding this entire file and
   how it fits with the compiler pipeline before making changes.  The suggested
   plan for implementing the compiler is provided on the project web page.
*)


(* helpers ------------------------------------------------------------------ *)

(* Map LL comparison operations to X86 condition codes *)
let compile_cnd = function
  | Ll.Eq  -> X86.Eq
  | Ll.Ne  -> X86.Neq
  | Ll.Slt -> X86.Lt
  | Ll.Sle -> X86.Le
  | Ll.Sgt -> X86.Gt
  | Ll.Sge -> X86.Ge



(* locals and layout -------------------------------------------------------- *)

(* One key problem in compiling the LLVM IR is how to map its local
   identifiers to X86 abstractions.  For the best performance, one
   would want to use an X86 register for each LLVM %uid.  However,
   since there are an unlimited number of %uids and only 16 registers,
   doing so effectively is quite difficult.  We will see later in the
   course how _register allocation_ algorithms can do a good job at
   this.

   A simpler, but less performant, implementation is to map each %uid
   in the LLVM source to a _stack slot_ (i.e. a region of memory in
   the stack).  Since LLVMlite, unlike real LLVM, permits %uid locals
   to store only 64-bit data, each stack slot is an 8-byte value.

   [ NOTE: For compiling LLVMlite, even i1 data values should be represented
   in 64 bit. This greatly simplifies code generation. ]

   We call the datastructure that maps each %uid to its stack slot a
   'stack layout'.  A stack layout maps a uid to an X86 operand for
   accessing its contents.  For this compilation strategy, the operand
   is always an offset from %rbp (in bytes) that represents a storage slot in
   the stack.
*)

type layout = (uid * X86.operand) list

(* A context contains the global type declarations (needed for getelementptr
   calculations) and a stack layout. *)
type ctxt = { tdecls : (tid * ty) list
            ; layout : layout
            }

(* useful for looking up items in tdecls or layouts *)
let lookup m x = List.assoc x m

let  list_first n l = 
  let rec lst_iter acc n l = 
    match n with 
    | 0 -> acc 
    | _ -> 
      (match l with 
      | [] -> acc
      | (x::xs) -> lst_iter (acc@[x]) (n-1) xs )
  in 
  lst_iter [] n l 

let list_drop n l = 
  let rec lst_iter n l = 
    match n with 
    | 0 -> l 
    | _ -> 
      (match l with 
       | [] -> []
       | (x::xs) -> lst_iter (n-1) xs )
  in 
  lst_iter n l

(* compiling operands  ------------------------------------------------------ *)

(* HELPERS --------------------------------------
   ----------------------------------------------
   -----------------------------------------BEGIN*)
let regn (n:int) : X86.operand option = 
  match n with  
  | 0 -> Some (Reg Rdi) | 1 -> Some (Reg Rsi) | 2 -> Some (Reg Rdx) 
  | 3 -> Some (Reg Rcx) | 4 -> Some (Reg R08) | 5 -> Some (Reg R09) 
  | _ -> None

let bp_offset (n:int) : operand = 
  Ind3(Lit (Int64.of_int (n * 8)), Rbp)


(* HELPERS --------------------------------------
   ----------------------------------------------
   -------------------------------------------END*)
(* LLVM IR instructions support several kinds of operands.

   LL local %uids live in stack slots, whereas global ids live at
   global addresses that must be computed from a label.  Constants are
   immediately available, and the operand Null is the 64-bit 0 value.

     NOTE: two important facts about global identifiers:

     (1) You should use (Platform.mangle gid) to obtain a string
     suitable for naming a global label on your platform (OS X expects
     "_main" while linux expects "main").

     (2) 64-bit assembly labels are not allowed as immediate operands.
     That is, the X86 code: movq _gid %rax which looks like it should
     put the address denoted by _gid into %rax is not allowed.
     Instead, you need to compute an %rip-relative address using the
     leaq instruction:   leaq _gid(%rip).

   One strategy for compiling instruction operands is to use a
   designated register (or registers) for holding the values being
   manipulated by the LLVM IR instruction. You might find it useful to
   implement the following helper function, whose job is to generate
   the X86 instruction that moves an LLVM operand into a designated
   destination (usually a register).
*)
let compile_operand (ctxt:ctxt) (dest:X86.operand) : Ll.operand -> ins =
  (* returns function that takes operand and returns *)
  function op -> 
    match op with
    | Null    -> Asm.(Movq, [Imm(Lit 0L); dest])
    | Const c -> Asm.(Movq, [Imm(Lit c); dest])
    | Gid   g -> Asm.(Leaq, [Ind3(X86.Lbl(Platform.mangle g), Rip); dest])
    | Id    u -> Asm.(Movq, [lookup ctxt.layout u; dest])                    



(* compiling call  ---------------------------------------------------------- *)

(* You will probably find it helpful to implement a helper function that
   generates code for the LLVM IR call instruction.

   The code you generate should follow the x64 System V AMD64 ABI
   calling conventions, which places the first six 64-bit (or smaller)
   values in registers and pushes the rest onto the stack.  Note that,
   since all LLVM IR operands are 64-bit values, the first six
   operands will always be placed in registers.  (See the notes about
   compiling fdecl below.)

   [ NOTE: It is the caller's responsibility to clean up arguments
   pushed onto the stack, so you must free the stack space after the
   call returns. ]

   [ NOTE: Don't forget to preserve caller-save registers (only if
   needed). ]
*)
(* %19 = call i8* @malloc(i64 8) *)
(* TODO:
   - Push current args to stack 

*)
let compile_call (ctxt:ctxt) (ret_ty:ty) (op:Ll.operand) (f_args:(ty * Ll.operand) list) : ins list = 
  (* Helper begin*)
  let reg_args = list_first 6 f_args in 
  let ith_reg i = 
    match regn i with
    | Some r -> r 
    | None -> failwith "compile call wtfff!!!" 
  in 

  (* When *)

  (* arguments to Regs*)
  let regs_to_stack_insns = 
    (* Movq ith argument to ith arg-register *)
    List.mapi (fun i (_, op) -> compile_operand ctxt (ith_reg i) op ) reg_args 
  in 
  (* rest of arguments to Stack → adjust Rsp *)
  let args_to_stack_insns_pairs = 
    let stack_args = list_drop 6 f_args |> List.rev in 
    (* Push all further arguments onto stack *)
    (* reverse list such that 7th argument comes first after setting up function frame *)
    List.map (fun (_, op) -> [compile_operand ctxt (Reg Rax) op; Pushq, [Reg Rax]]) stack_args
  in 
  let args_to_stack_insns = List.concat args_to_stack_insns_pairs in 

  (* call fn *)
  (* global → call function label 
     local  → Move into Rax and then call it
  *)
  let call_fn_insns = 
    match op with 
    | Gid gid -> [Callq, [Imm (Lbl (Platform.mangle gid))]]
    | Id uid  -> [compile_operand ctxt (Reg Rax) op; Callq, [Reg Rax]]
  in 

  let clean_stack_insns = 
    let amt_of_cleanup = max 0 ((List.length (f_args)) - 6) in 
    (* Adjust Stack pointer by number of arguments we pushed to stack *)
    [Addq, [Imm (Lit (Int64.of_int (8 * amt_of_cleanup))); Reg Rsp]]
  in
  (* push everything onto stack *)
  regs_to_stack_insns
  @ args_to_stack_insns
  (* execute function call*)
  @ call_fn_insns
  (* restore by popping from stack into regs *)
  @ clean_stack_insns 
  (* store results according to return type *)


(* compiling getelementptr (gep)  ------------------------------------------- *)

(* The getelementptr instruction computes an address by indexing into
   a datastructure, following a path of offsets.  It computes the
   address based on the size of the data, which is dictated by the
   data's type.

   To compile getelementptr, you must generate x86 code that performs
   the appropriate arithmetic calculations.
*)

(* [size_ty] maps an LLVMlite type to a size in bytes.
    (needed for getelementptr)

   - the size of a struct is the sum of the sizes of each component
   - the size of an array of t's with n elements is n * the size of t
   - all pointers, I1, and I64 are 8 bytes
   - the size of a named type is the size of its definition

   - Void, i8, and functions have undefined sizes according to LLVMlite.
     Your function should simply return 0 in those cases
*)
let rec size_ty (tdecls:(tid * ty) list) (t:Ll.ty) : int =
  match t with 
  | Void |  I8  | Fun _ -> 0
  |   I1 | I64  | Ptr _ -> 8
  | Struct t_lst        -> List.fold_left (fun acc ty -> acc + (size_ty tdecls ty)) 0 t_lst
  | Array (n, arr_t)    -> n * (size_ty tdecls arr_t) 
  | Namedt tid          -> size_ty tdecls (lookup tdecls tid)

(* Generates code that computes a pointer value.

   1. op must be of pointer type: t*

   2. the value of op is the base address of the calculation

   3. the first index in the path is treated as the index into an array
     of elements of type t located at the base address

   4. subsequent indices are interpreted according to the type t:

     - if t is a struct, the index must be a constant n and it
       picks out the n'th element of the struct. [ NOTE: the offset
       within the struct of the n'th element is determined by the
       sizes of the types of the previous elements ]

     - if t is an array, the index can be any operand, and its
       value determines the offset within the array.

     - if t is any other type, the path is invalid

   5. if the index is valid, the remainder of the path is computed as
      in (4), but relative to the type f the sub-element picked out
      by the path so far
*)

  


let compile_gep (ctxt:ctxt) (op : Ll.ty * Ll.operand) (path: Ll.operand list) : ins list =
  let (pointer_type, operand) = op in 
  let base_addr_insns = [compile_operand ctxt (Reg Rax) operand] in 
  let struct_size_of_first (n:int) (start_type:Ll.ty) (t_lst:Ll.ty list) = 
    let first_n_types = list_first n t_lst in
    (* sum up the size of the first n fields inside the struct*)
    let ret_ty = List.nth t_lst n in  
    let (first_n_size, _) = List.fold_left (fun (sum,t) new_t -> (sum + size_ty ctxt.tdecls new_t, new_t) ) (0, start_type) first_n_types in
    (if n > List.length t_lst then failwith("compile_gep wtff!!") else ());
    (Imm(Lit(Int64.of_int first_n_size)), ret_ty) 
  in
  (* assume only struct *)
  (* ie we have pointer_op is **)
  let rec iterate_path_insns (curr_p_type:Ll.ty) (path:Ll.operand list) (acc:ins list) : ins list = 
    (* we process the current type with the current field-indice from the path*)
    match curr_p_type, path  with 
    | (_, []) -> acc
    | (Struct (start_type::t_lst)),(Const idx::path_rest) -> 
      let (size, go_into_type)= struct_size_of_first (Int64.to_int idx) start_type t_lst in 
      (* call again where
      curr_p_type is "new type we dove into" 
      path_rest is the path after processing one index
      new acc = added instruction for size offset *)
      (* add the size_ty of the first n fields to Rax as an offset *)
      iterate_path_insns go_into_type path_rest (acc @ [Addq, [size ; Reg Rax]] )
    | (Array(l, arr_ty), offset_op::path_rest) ->
      let size_of_arr_elems = Imm(Lit(Int64.of_int (size_ty ctxt.tdecls arr_ty  )))in
      let add_arr_elem_size_insns = 
        [compile_operand ctxt (Reg Rcx) offset_op; 
         Imulq, [size_of_arr_elems; Reg Rcx]; 
         Addq, [Reg Rcx; Reg Rax]]
      in
      iterate_path_insns arr_ty path_rest (acc @ add_arr_elem_size_insns)
    (* | (Array(l, arr_ty), Const idx::path_rest) ->
      let arr_elems_size = Imm(Lit(Int64.of_int (size_ty ctxt.tdecls arr_ty * 8))) in
      iterate_path_insns arr_ty path_rest (acc @ [Addq, [arr_elems_size; Reg Rax]]) *)
    | (Namedt ty, pth) -> iterate_path_insns (lookup ctxt.tdecls ty) pth acc
    | (Void , _) -> failwith ("gep void not valid ")
    | (I64 , _) -> failwith ("gep weird ass  ")
    | (Ptr p, _) -> failwith ("gep weird ass ")
    | _ -> failwith(" gep: type not valid ")
  in
  
  (*top level, check if type is pointer *)
  match op with 
  | (Ptr ptr_ty, op_base_addr ) -> compile_operand ctxt (Reg Rax) op_base_addr::iterate_path_insns (Array(0,ptr_ty)) path []
  | _ ->failwith("nicki ist ein ei ")

(* compiling instructions  -------------------------------------------------- *)

(* The result of compiling a single LLVM instruction might be many x86
   instructions.  We have not determined the structure of this code
   for you. Some of the instructions require only a couple of assembly
   instructions, while others require more.  We have suggested that
   you need at least compile_operand, compile_call, and compile_gep
   helpers; you may introduce more as you see fit.

   Here are a few notes:

   - Icmp:  the Setb instruction may be of use.  Depending on how you
     compile Cbr, you may want to ensure that the value produced by
     Icmp is exactly 0 or 1.

   - Load & Store: these need to dereference the pointers. Const and
     Null operands aren't valid pointers.  Don't forget to
     Platform.mangle the global identifier.

   - Alloca: needs to return a pointer into the stack

   - Bitcast: does nothing interesting at the assembly level
*)
let compile_insn (ctxt:ctxt) ((uid:uid), (i:Ll.insn)) : X86.ins list =
  (* compile each callable Ll.insn into a list of X86.ins *)
  (* each instruction result should end up in memory at location: lookup ctxt.layout uid *)

  (* op1 → Rcx, op2 → Rax *) 
  (* let movq_to_reg (op:Ll.operand) (r:X86.reg) = (Movq, [compile_operand ctxt op; r]) in  *)
  let movq_to_regs (op1:Ll.operand) (op2:Ll.operand) = [compile_operand ctxt (Reg Rcx) op1 ; compile_operand ctxt (Reg Rax) op2] in 
  (* store "local" in mem *)
  let store_local (r:X86.operand)  = [Movq, [r; lookup ctxt.layout uid]] in
  match i with 
  | Binop (bop, t, op1, op2) -> 
    let bin_insns (opc:X86.opcode) = 
      (movq_to_regs op2 op1) 
      @ [opc, [Reg Rcx; Reg Rax]]             (* operation on Rcx,Rax *)
      @ (store_local (Reg Rax)) in 
    (match bop with
      | Add  -> bin_insns Addq
      | Sub  -> bin_insns Subq
      | Mul  -> bin_insns Imulq
      | Shl  -> bin_insns Shlq
      | Lshr -> bin_insns Shrq
      | Ashr -> bin_insns Sarq
      | And  -> bin_insns Andq
      | Or   -> bin_insns  Orq
      | Xor  -> bin_insns Xorq)
  | Icmp (cc, t, op1, op2) ->
    (movq_to_regs op1 op2)                          (* op1 → Rcx, op2 → Rax *)
    @ [Cmpq, [Reg Rax; Reg Rcx];                    (* set flags: ← op2 - op1 *)
       Set (compile_cnd cc), [Reg Rax];             (* store 0 or 1 into Rax*)
       Andq, [Imm(Lit 1L); Reg Rax]]                (* set upper bytes to 0000*)
    @ (store_local (Reg Rax))                       (* store local into mem *)
    
  | Alloca t -> 
    [Pushq, [Imm(Lit 0L)]] 
    @ store_local (Reg Rsp)
  | Load (t, op) -> 
    [compile_operand ctxt (Reg Rcx) op;            (* Put memory address into Rcx*)
     Movq, [Ind2(Rcx); Reg Rax]]                    (* Access mem address stored in Rcx and put val into Rax *)
    @ store_local (Reg Rax)                        (* Store local into mem *)
  | Store (t, op1, op2) -> 
    (match op2 with 
    | Id uid -> 
      (movq_to_regs op1 op2)                     (* Move value into Rcx, mem addr into Rax *) 
      @ [Movq, [Reg Rcx; Ind2(Rax)]]             (* Move value into into the mem addr that Rax holds *)
    | Gid gid -> 
      [compile_operand ctxt (Reg Rax) op1;                           (* Move val into Rax *)       
        Movq, [Reg Rax; Ind3( Lbl (Platform.mangle gid), Rip)]])     (* Move val from Rax to Rip-offset*)   
  | Call (t, op, lst) -> 
    let return_insns = 
      match t with 
      | Void -> [] 
      | _    -> store_local (Reg Rax)
    in 
    (compile_call ctxt t op lst) @ return_insns
  | Bitcast (t1, op, t2) -> 
    [compile_operand ctxt (Reg Rax) op] @ store_local (Reg Rax) 
  | Gep (t, op, opl) -> 
    (* failwith ("GEP not implemented") *)
    (compile_gep ctxt (t,op) opl) @  store_local (Reg Rax) 


(* compiling terminators  --------------------------------------------------- *)

(* prefix the function name [fn] to a label to ensure that the X86 labels are
   globally unique . *)
let mk_lbl (fn:string) (l:string) = fn ^ "." ^ l

(* Compile block terminators is not too difficult:

   - Ret should properly exit the function: freeing stack space,
     restoring the value of %rbp, and putting the return value (if
     any) in %rax.

   - Br should jump

   - Cbr branch should treat its operand as a boolean conditional

   [fn] - the name of the function containing this terminator
*)
let compile_terminator (fn:string) (ctxt:ctxt) (t:Ll.terminator) : ins list =
  let collapse_frame_insns =  [Movq, [Reg Rbp; Reg Rsp];
                               Popq, [Reg Rbp];
                               Retq, []            ] in 
  match t with 
  | Ret (t, None)    -> collapse_frame_insns (* put return value from Rax into Rax*)
  | Ret (t, Some op) -> (compile_operand ctxt (Reg Rax) op)::collapse_frame_insns (* put return value in %Rax *)
  | Br lbl           -> [Jmp, [Imm( Lbl(mk_lbl fn lbl))]]
  | Cbr (op, lbl1, lbl2) -> 
    [compile_operand ctxt (Reg Rcx) op; 
     Cmpq, [Imm(Lit 1L); Reg Rcx];
     J Eq, [Imm (Lbl(mk_lbl fn lbl1))];
     Jmp , [Imm (Lbl(mk_lbl fn lbl2))]]
  | _ -> failwith "compile_terminator wtf!!"

(* compiling blocks --------------------------------------------------------- *)

(* We have left this helper function here for you to complete. 
   [fn] - the name of the function containing this block
   [ctxt] - the current context
   [blk]  - LLVM IR code for the block
*)
let compile_block (fn:string) (ctxt:ctxt) (blk:Ll.block) : ins list =
  (* apply compile compile_insn to each instruction of block*)
  let snd (_,x) = x in 
  let all_insns = List.concat_map (compile_insn ctxt) (blk.insns) in 
  let term_insns = compile_terminator fn ctxt (snd blk.term) in 
  all_insns @ term_insns

let compile_lbl_block fn lbl ctxt blk : elem =
  Asm.text (mk_lbl fn lbl) (compile_block fn ctxt blk)



(* compile_fdecl ------------------------------------------------------------ *)


(* This helper function computes the location of the nth incoming
   function argument: either in a register or relative to %rbp,
   according to the calling conventions.  You might find it useful for
   compile_fdecl.

   [ NOTE: the first six arguments are numbered 0 .. 5 ]
*)
let arg_loc (n : int) : operand =
  match regn n with
  | Some r -> r (*register returned*)
  | None -> bp_offset (n-4) (*stack addr returned*)

(* We suggest that you create a helper function that computes the
   stack layout for a given function declaration.

   - each function argument should be copied into a stack slot
   - in this (inefficient) compilation strategy, each local id
     is also stored as a stack slot.
   - see the discussion about locals
*)

(* given :
   - funct args 
   - block: list of instructions eg "%1 = add i64 %x1, %x2"
   
   
   return:
   type layout = (uid * X86.operand) list
   *)
let stack_layout (args : uid list) ((block, lbled_blocks):cfg) : layout =
  (* map each block to its list of uids*)
  let block_uids (b:block) : uid list = List.map (fun (u,i) -> u) b.insns in
  (* map all blocks to their uids *)
  let all_block_uids = List.concat_map (fun (lbl,b) -> block_uids b) (("entry",block)::lbled_blocks) in
  (* map each uid to its position i as a bp_offset*)
  (* what should the postion be offset by *)
  List.mapi (fun i uid -> (uid, bp_offset (-(i+1)))) (args @ all_block_uids)

(* The code for the entry-point of a function must do several things:

   - since our simple compiler maps local %uids to stack slots,
     compiling the control-flow-graph body of an fdecl requires us to
     compute the layout (see the discussion of locals and layout)

   - the function code should also comply with the calling
     conventions, typically by moving arguments out of the parameter
     registers (or stack slots) into local storage space.  For our
     simple compilation strategy, that local storage space should be
     in the stack. (So the function parameters can also be accounted
     for in the layout.)

   - the function entry code should allocate the stack storage needed
     to hold all of the local stack slots.
*)
let compile_fdecl (tdecls:(tid * ty) list) (name:string) ({ f_ty; f_param; f_cfg }:fdecl) : prog =
  let fst (x,_) = x in 
  let snd (_,x) = x in 
  let fun_lbl = Platform.mangle name in 
  let layout = stack_layout f_param f_cfg in
  let ctxt = {tdecls = tdecls; layout = layout} in 
  let stack_frame_size = (List.length layout) * 8  in 
  let stack_frame_alligned = (if stack_frame_size mod 16 = 0 then stack_frame_size else stack_frame_size + 8) |> Int64.of_int in
  let set_stack_frame_asm = 
    (* asm_txt:
       - push rbp
       - rbp ← rsp 
       - rsp ← rsp - #elements we push to stack * 8
       - push all elements to stack
       *)
    Asm.([Pushq,[Reg Rbp];
          Movq, [Reg Rsp; Reg Rbp];
          Subq, [Imm( Lit stack_frame_alligned); Reg Rsp]
          ]) in 

  let move_arguments_to_stack_asm = 
    (* take all arguments and move them to their stack_address *)
    (* Move to Rcx first in case arg_loc is a stack_address*)
    f_param
    (* for every arg, write the asm to move to stack *)
    |> List.mapi (fun i uid -> Asm.([Movq,[arg_loc i; Reg Rcx];Movq,[Reg Rcx; lookup layout uid]])) 
    (*concat to get one Asm elem*)
    |> List.concat in 
  let entry_block_elem = compile_block name ctxt (fst f_cfg) in 
  let function_entry_asm = 
    set_stack_frame_asm 
    @ move_arguments_to_stack_asm 
    @ entry_block_elem in 

  let block_elems = List.map (fun (lbl, blk) -> compile_lbl_block name lbl ctxt blk) (snd f_cfg) in 
  
  (Asm.gtext fun_lbl function_entry_asm) :: block_elems

(* compile_gdecl ------------------------------------------------------------ *)
(* Compile a global value into an X86 global data declaration and map
   a global uid to its associated X86 label.
*)
let rec compile_ginit : ginit -> X86.data list = function
  | GNull     -> [Quad (Lit 0L)]
  | GGid gid  -> [Quad (Lbl (Platform.mangle gid))]
  | GInt c    -> [Quad (Lit c)]
  | GString s -> [Asciz s]
  | GArray gs | GStruct gs -> List.map compile_gdecl gs |> List.flatten
  | GBitcast (t1,g,t2) -> compile_ginit g

and compile_gdecl (_, g) = compile_ginit g


(* compile_prog ------------------------------------------------------------- *)
let compile_prog {tdecls; gdecls; fdecls} : X86.prog =
  let g = fun (lbl, gdecl) -> Asm.data (Platform.mangle lbl) (compile_gdecl gdecl) in
  let f = fun (name, fdecl) -> compile_fdecl tdecls name fdecl in
  (List.map g gdecls) @ (List.map f fdecls |> List.flatten)
