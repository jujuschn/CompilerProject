(* This file contains ai generated code *)
(** Alias Analysis *)

open Ll
open Datastructures

(* The lattice of abstract pointers ----------------------------------------- *)
module SymPtr =
  struct
    type t = MayAlias           (* uid names a pointer that may be aliased *)
           | Unique             (* uid is the unique name for a pointer *)
           | UndefAlias         (* uid is not in scope or not a pointer *)

    let compare : t -> t -> int = Pervasives.compare

    let to_string = function
      | MayAlias -> "MayAlias"
      | Unique -> "Unique"
      | UndefAlias -> "UndefAlias"

  end

(* The analysis computes, at each program point, which UIDs in scope are a unique name
   for a stack slot and which may have aliases *)
type fact = SymPtr.t UidM.t

(* flow function across Ll instructions ------------------------------------- *)
(* TASK: complete the flow function for alias analysis. 

   - After an alloca, the defined UID is the unique name for a stack slot
   - A pointer returned by a load, call, bitcast, or GEP may be aliased
   - A pointer passed as an argument to a call, bitcast, GEP, or store
     may be aliased
   - Other instructions do not define pointers

 *)

(* Auxiliary insertion operation *)
let insert_classification (id : uid) (n : SymPtr.t) (mapping : fact) : fact =
  match UidM.find_opt id mapping with
  | None -> UidM.add id n mapping
  | Some SymPtr.Unique -> UidM.add id n mapping
  | Some SymPtr.MayAlias -> 
      (* Only update if n is strictly greater than MayAlias *)
      (match n with
       | SymPtr.UndefAlias -> mapping (* MayAlias > UndefAlias, keep old *)
       | SymPtr.MayAlias -> mapping   (* Equal, keep old *)
       | SymPtr.Unique -> UidM.add id n mapping (* Unique > MayAlias, update *)
      )
  | Some SymPtr.UndefAlias -> mapping (* Leave unchanged *)
  | Some _ -> failwith "Unexpected classification value in mapping"

let insn_flow ((u,i):uid * insn) (d:fact) : fact =
  match i with
  | Alloca _ -> 
      (* Always record result identifier as Unique, overwriting any previous classification *)
      UidM.add u SymPtr.Unique d
      
  | Load (ptr_ty, op) ->
      (match ptr_ty with
       | Ptr (Ptr _) -> 
           (* Load of pointer-to-pointer: result is MayAlias *)
           insert_classification u SymPtr.MayAlias d
       | Ptr _ -> 
           (* Load of pointer (but not pointer-to-pointer): no change *)
           d
       | _ -> 
           (* Not a pointer load: no change *)
           d)
           
  | Store (val_ty, src_op, dst_op) ->
      (match val_ty, src_op with
       | Ptr _, Id src_id -> 
           (* Store of pointer value that is a plain identifier *)
           insert_classification src_id SymPtr.MayAlias d
       | _ -> 
           (* Store doesn't meet conditions: no change *)
           d)
           
  | Call (ret_ty, _, args) ->
      (* First handle return value if it's a pointer *)
      let d' = 
        (match ret_ty with
         | Ptr _ -> insert_classification u SymPtr.MayAlias d
         | _ -> d)
      in
      (* Then handle each argument that is a pointer identifier *)
      List.fold_left (fun acc (arg_ty, arg_op) ->
        match arg_ty, arg_op with
        | Ptr _, Id arg_id -> insert_classification arg_id SymPtr.MayAlias acc
        | _ -> acc
      ) d' args
      
  | Bitcast (src_ty, src_op, dst_ty) ->
      (* First handle source if it's a pointer identifier *)
      let d' = 
        (match src_ty, src_op with
         | Ptr _, Id src_id -> insert_classification src_id SymPtr.MayAlias d
         | _ -> d)
      in
      (* Then handle destination if it's a pointer *)
      (match dst_ty with
       | Ptr _ -> insert_classification u SymPtr.MayAlias d'
       | _ -> d')
       
  | Gep (base_ty, base_op, _) ->
      (match base_ty with
       | Ptr _ ->
           (* Base type is pointer: result is MayAlias *)
           let d' = insert_classification u SymPtr.MayAlias d in
           (* If base operand is plain identifier, also mark it MayAlias *)
           (match base_op with
            | Id base_id -> insert_classification base_id SymPtr.MayAlias d'
            | _ -> d')
       | _ -> 
           (* Base type is not pointer: no change *)
           d)
           
  | _ -> 
      (* Other instructions: no change *)
      d


(* The flow function across terminators is trivial: they never change alias info *)
let terminator_flow t (d:fact) : fact = d

(* module for instantiating the generic framework --------------------------- *)
module Fact =
  struct
    type t = fact
    let forwards = true

    let insn_flow = insn_flow
    let terminator_flow = terminator_flow
    
    (* UndefAlias is logically the same as not having a mapping in the fact. To
       compare dataflow facts, we first remove all of these *)
    let normalize : fact -> fact = 
      UidM.filter (fun _ v -> v != SymPtr.UndefAlias)

    let compare (d:fact) (e:fact) : int = 
      UidM.compare SymPtr.compare (normalize d) (normalize e)

    let to_string : fact -> string =
      UidM.to_string (fun _ v -> SymPtr.to_string v)

    (* TASK: complete the "combine" operation for alias analysis.

       The alias analysis should take the join over predecessors to compute the
       flow into a node. You may find the UidM.merge function useful.

       It may be useful to define a helper function that knows how to take the
       join of two SymPtr.t facts.
    *)
    let combine (ds:fact list) : fact =
      (* Helper function to join two SymPtr.t values *)
      let join_symptr (a : SymPtr.t) (b : SymPtr.t) : SymPtr.t =
        match a, b with
        | SymPtr.Unique, SymPtr.Unique -> SymPtr.Unique
        | SymPtr.Unique, SymPtr.MayAlias -> SymPtr.MayAlias
        | SymPtr.MayAlias, SymPtr.Unique -> SymPtr.MayAlias
        | SymPtr.MayAlias, SymPtr.MayAlias -> SymPtr.MayAlias
        | SymPtr.UndefAlias, b -> b  (* UndefAlias is left identity *)
        | SymPtr.Unique, SymPtr.UndefAlias -> SymPtr.MayAlias
        | SymPtr.MayAlias, SymPtr.UndefAlias -> SymPtr.MayAlias
        | _, _ -> SymPtr.MayAlias  (* Any other case *)
      in
      
      (* Helper function to merge two facts *)
      let merge_two_facts (f1 : fact) (f2 : fact) : fact =
        UidM.merge (fun _key v1_opt v2_opt ->
          match v1_opt, v2_opt with
          | None, None -> None
          | Some v, None -> Some v
          | None, Some v -> Some v
          | Some v1, Some v2 -> Some (join_symptr v1 v2)
        ) f1 f2
      in
      
      match ds with
      | [] -> UidM.empty
      | [single_fact] -> single_fact
      | first :: rest -> List.fold_left merge_two_facts first rest
  end

(* instantiate the general framework ---------------------------------------- *)
module Graph = Cfg.AsGraph (Fact)
module Solver = Solver.Make (Fact) (Graph)

(* expose a top-level analysis operation ------------------------------------ *)
let analyze (g:Cfg.t) : Graph.t =
  (* the analysis starts with every node set to bottom (the map of every uid 
     in the function to UndefAlias *)
  let init l = UidM.empty in

  (* the flow into the entry node should indicate that any pointer parameter 
     to the function may be aliased *)
  let alias_in = 
    List.fold_right 
      (fun (u,t) -> match t with
                    | Ptr _ -> UidM.add u SymPtr.MayAlias
                    | _ -> fun m -> m) 
      g.Cfg.args UidM.empty 
  in
  let fg = Graph.of_cfg init alias_in g in
  Solver.solve fg
