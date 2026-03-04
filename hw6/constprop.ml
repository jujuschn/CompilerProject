(*
(* This file contains ai generated code *)
open Ll
open Datastructures

(* The lattice of symbolic constants ---------------------------------------- *)
module SymConst =
  struct
    type t = NonConst           (* Uid may take on multiple values at runtime *)
           | Const of int64     (* Uid will always evaluate to const i64 or i1 *)
           | UndefConst         (* Uid is not defined at the point *)

    let compare s t =
      match (s, t) with
      | (Const i, Const j) -> Int64.compare i j
      | (NonConst, NonConst) | (UndefConst, UndefConst) -> 0
      | (NonConst, _) | (_, UndefConst) -> 1
      | (UndefConst, _) | (_, NonConst) -> -1

    let to_string : t -> string = function
      | NonConst -> "NonConst"
      | Const i -> Printf.sprintf "Const (%LdL)" i
      | UndefConst -> "UndefConst"

    
  end

(* The analysis computes, at each program point, which UIDs in scope will evaluate 
   to integer constants *)
type fact = SymConst.t UidM.t



(* flow function across Ll instructions ------------------------------------- *)
(* - Uid of a binop or icmp with const arguments is constant-out
   - Uid of a binop or icmp with an UndefConst argument is UndefConst-out
   - Uid of a binop or icmp with an NonConst argument is NonConst-out
   - Uid of stores and void calls are UndefConst-out
   - Uid of all other instructions are NonConst-out
 *)
let insn_flow (u,i:uid * insn) (d:fact) : fact =
  failwith "Constprop.insn_flow unimplemented"

(* The flow function across terminators is trivial: they never change const info *)
let terminator_flow (t:terminator) (d:fact) : fact = d

(* module for instantiating the generic framework --------------------------- *)
module Fact =
  struct
    type t = fact
    let forwards = true

    let insn_flow = insn_flow
    let terminator_flow = terminator_flow
    
    let normalize : fact -> fact = 
      UidM.filter (fun _ v -> v != SymConst.UndefConst)

    let compare (d:fact) (e:fact) : int  = 
      UidM.compare SymConst.compare (normalize d) (normalize e)

    let to_string : fact -> string =
      UidM.to_string (fun _ v -> SymConst.to_string v)

    (* The constprop analysis should take the meet over predecessors to compute the
       flow into a node. You may find the UidM.merge function useful *)
    let combine (ds:fact list) : fact = 
      failwith "Constprop.Fact.combine unimplemented"
  end

(* instantiate the general framework ---------------------------------------- *)
module Graph = Cfg.AsGraph (Fact)
module Solver = Solver.Make (Fact) (Graph)

(* expose a top-level analysis operation ------------------------------------ *)
let analyze (g:Cfg.t) : Graph.t =
  (* the analysis starts with every node set to bottom (the map of every uid 
     in the function to UndefConst *)
  let init l = UidM.empty in

  (* the flow into the entry node should indicate that any parameter to the
     function is not a constant *)
  let cp_in = List.fold_right 
    (fun (u,_) -> UidM.add u SymConst.NonConst)
    g.Cfg.args UidM.empty 
  in
  let fg = Graph.of_cfg init cp_in g in
  Solver.solve fg


(* run constant propagation on a cfg given analysis results ----------------- *)
(* HINT: your cp_block implementation will probably rely on several helper 
   functions.                                                                 *)
let run (cg:Graph.t) (cfg:Cfg.t) : Cfg.t =
  let open SymConst in
  

  let cp_block (l:Ll.lbl) (cfg:Cfg.t) : Cfg.t =
    let b = Cfg.block cfg l in
    let cb = Graph.uid_out cg l in
    failwith "Constprop.cp_block unimplemented"
  in

  LblS.fold cp_block (Cfg.nodes cfg) cfg
*) 
open Ll
open Datastructures

(* The lattice of symbolic constants ---------------------------------------- *)
module SymConst =
  struct
    type t = NonConst           (* Uid may take on multiple values at runtime *)
           | Const of int64     (* Uid will always evaluate to const i64 or i1 *)
           | UndefConst         (* Uid is not defined at the point *)

    let compare s t =
      match (s, t) with
      | (Const i, Const j) -> Int64.compare i j
      | (NonConst, NonConst) | (UndefConst, UndefConst) -> 0
      | (NonConst, _) | (_, UndefConst) -> 1
      | (UndefConst, _) | (_, NonConst) -> -1

    let to_string : t -> string = function
      | NonConst -> "NonConst"
      | Const i -> Printf.sprintf "Const (%LdL)" i
      | UndefConst -> "UndefConst"

    
  end

(* The analysis computes, at each program point, which UIDs in scope will evaluate 
   to integer constants *)
type fact = SymConst.t UidM.t



(* flow function across Ll instructions ------------------------------------- *)
(* - Uid of a binop or icmp with const arguments is constant-out
   - Uid of a binop or icmp with an UndefConst argument is UndefConst-out
   - Uid of a binop or icmp with an NonConst argument is NonConst-out
   - Uid of stores and void calls are UndefConst-out
   - Uid of all other instructions are NonConst-out
 *)

let getconst op d = 
  match op with 
  | Const i -> SymConst.Const i
  | Id id -> 
    (match UidM.find_opt id d with 
    | Some x -> x
    | None -> SymConst.NonConst)
  | Gid _ -> SymConst.NonConst
  | _ -> SymConst.UndefConst
  

let constcomp cnd op1 op2 = 
  match cnd with 
  | Eq -> if op1 = op2 then  1L else  0L
  | Ne -> if op1 != op2 then  1L else  0L
  | Slt -> if op1 < op2 then  1L else  0L
  | Sle -> if op1 <= op2 then  1L else  0L
  | Sgt -> if op1 > op2 then  1L else  0L
  | Sge -> if op1 >= op2 then  1L else  0L
  | _ -> failwith "idk"
  
let binop oper op1 op2 = 
  match oper with 
  | Add -> Int64.add op1 op2
  | Sub -> Int64.sub op1 op2
  | Mul -> Int64.mul op1 op2
  | And -> Int64.logand op1 op2
  | Or -> Int64.logor op1 op2
  | Xor -> Int64.logxor op1 op2
  | Ashr -> Int64.shift_right op1 (Int64.to_int op2)
  | Lshr -> Int64.shift_right_logical op1 (Int64.to_int op2)
  | Shl -> Int64.shift_left op1 (Int64.to_int op2)
  | _ -> failwith "idk"

let insn_flow (u,i:uid * insn) (d:fact) : fact =
  match i with
  | Binop (bop, ty, op1, op2) -> 
    let op1 = getconst op1 d in
    let op2 = getconst op2 d in
    let res = 
      (match op1, op2 with 
      | SymConst.Const i, SymConst.Const j -> SymConst.Const (binop bop i j)
      | SymConst.UndefConst, _ | _, SymConst.UndefConst -> SymConst.UndefConst
      | SymConst.NonConst, _ | _, SymConst.NonConst -> SymConst.NonConst)
    in
    UidM.add u res d
  | Alloca _ -> UidM.add u SymConst.NonConst d
  | Load _ -> UidM.add u SymConst.NonConst d
  | Store (ty, op1, Id id) | Store (ty, op1, Gid id) ->
   ( match ty with 
    | Void -> UidM.add id SymConst.UndefConst d
    | _ -> UidM.add id SymConst.NonConst d)
  | Icmp (cnd, ty, op1, op2) -> 
    let op1 = getconst op1 d in
    let op2 = getconst op2 d in
    let res = 
      (match op1, op2 with 
      | SymConst.Const i, SymConst.Const j -> SymConst.Const (constcomp cnd i j)
      | SymConst.UndefConst, _ | _, SymConst.UndefConst -> SymConst.UndefConst
      | SymConst.NonConst, _ | _, SymConst.NonConst -> SymConst.NonConst)
    in
    UidM.add u res d
  | Call (ty, op, list) ->
    (match ty with 
      | Void -> UidM.add u SymConst.UndefConst d
      | _ -> UidM.add u SymConst.NonConst d)
  | Bitcast _ -> UidM.add u SymConst.NonConst d
  | Gep _ -> UidM.add u SymConst.NonConst d
  | _ -> failwith "stop"

(* The flow function across terminators is trivial: they never change const info *)
let terminator_flow (t:terminator) (d:fact) : fact = d

(* module for instantiating the generic framework --------------------------- *)
module Fact =
  struct
    type t = fact
    let forwards = true

    let insn_flow = insn_flow
    let terminator_flow = terminator_flow
    
    let normalize : fact -> fact = 
      UidM.filter (fun _ v -> v != SymConst.UndefConst)

    let compare (d:fact) (e:fact) : int  = 
      UidM.compare SymConst.compare (normalize d) (normalize e)

    let to_string : fact -> string =
      UidM.to_string (fun _ v -> SymConst.to_string v)

    (* The constprop analysis should take the meet over predecessors to compute the
       flow into a node. You may find the UidM.merge function useful *)

      let join a b = 
        match a, b with 
        | SymConst.Const i, SymConst.Const j -> if i = j then SymConst.Const i else SymConst.NonConst
        | SymConst.UndefConst, _ | _, SymConst.UndefConst -> SymConst.UndefConst
        | SymConst.NonConst, _ | _, SymConst.NonConst -> SymConst.NonConst
      
      let merge2 why a b = 
        match a, b with 
        | Some a, Some b -> Some (join a b)
        | Some a, None -> Some a
        | None, Some b -> Some b
        | None, None -> None
        
       
    let combine (ds:fact list) : fact = 
      match ds with 
        | (x::y::s) -> let merged = UidM.merge merge2 x y in 
                   List.fold_left (fun acc e -> UidM.merge merge2 acc e) merged s
        | [x] -> x
  
        | [] -> UidM.empty
  end

(* instantiate the general framework ---------------------------------------- *)
module Graph = Cfg.AsGraph (Fact)
module Solver = Solver.Make (Fact) (Graph)

(* expose a top-level analysis operation ------------------------------------ *)
let analyze (g:Cfg.t) : Graph.t =
  (* the analysis starts with every node set to bottom (the map of every uid 
     in the function to UndefConst *)
  let init l = UidM.empty in

  (* the flow into the entry node should indicate that any parameter to the
     function is not a constant *)
  let cp_in = List.fold_right 
    (fun (u,_) -> UidM.add u SymConst.NonConst)
    g.Cfg.args UidM.empty 
  in
  let fg = Graph.of_cfg init cp_in g in
  Solver.solve fg


(* run constant propagation on a cfg given analysis results ----------------- *)
(* HINT: your cp_block implementation will probably rely on several helper 
   functions.                                                                 *)


let run (cg:Graph.t) (cfg:Cfg.t) : Cfg.t =
  let open SymConst in
  
let resolve (op:operand) (d:SymConst.t UidM.t) : operand = 
  match op with
  | Id id -> 
    (match UidM.find_opt id d with 
    | Some (Const (mem)) -> Const mem
    | _ -> op)
  | _ -> op
in
let newinst i d = 
  match i with 
  | Binop (bop, ty, op1, op2) -> 
    let op1 = resolve op1 d in
    let op2 = resolve op2 d in
    Binop (bop, ty, op1, op2)
  | Alloca _ -> i
  | Load _ -> i
  | Store (ty, op1, op2) -> 
    let op1 = resolve op1 d in
    let op2 = resolve op2 d in
    Store (ty, op1, op2)
  | Icmp (cnd, ty, op1, op2) -> 
    let op1 = resolve op1 d in
    let op2 = resolve op2 d in
    Icmp (cnd, ty, op1, op2)
  | Call (ty, op, list) ->
    let op = resolve op d in
    let list = List.map (fun (ty, op) -> (ty, resolve op d)) list in
    Call (ty, op, list)
  | Bitcast _ -> i
  | Gep (ty, op, list) -> 
    let op = resolve op d in
    let list = List.map (fun op -> resolve op d) list in
    Gep (ty, op, list)
  in

  let cp_block (l:Ll.lbl) (cfg:Cfg.t) : Cfg.t =
    let b = Cfg.block cfg l in
    let cb = Graph.uid_out cg l in
    let newinsns = List.fold_left (fun acc (uid, i) -> 
      acc @ [(uid, newinst i (cb uid))]
    ) [] b.insns in

    let (tid, term) = b.term in
      let const = cb tid in
        let newterm = 
            begin match term with 
            | Ret (ty, Some op) -> Ret (ty, Some (resolve op const))
            | Cbr (op, l1, l2) -> Cbr (resolve op const, l1, l2)
            | Ret (ty, _) -> term 
            | Br _ -> term
          end in 
    let b = {insns = newinsns; term = (tid, newterm)} in
    Cfg.add_block l b cfg
  in

  LblS.fold cp_block (Cfg.nodes cfg) cfg
