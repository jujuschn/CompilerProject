
(* This file contains ai generated code *)
(** Dead Code Elimination  *)
open Ll
open Datastructures


(* expose a top-level analysis operation ------------------------------------ *)
(* TASK: This function should optimize a block by removing dead instructions
   - lb: a function from uids to the live-OUT set at the 
     corresponding program point
   - ab: the alias map flowing IN to each program point in the block
   - b: the current ll block

   Note: 
     Call instructions are never considered to be dead (they might produce
     side effects)

     Store instructions are not dead if the pointer written to is live _or_
     the pointer written to may be aliased.

     Other instructions are dead if the value they compute is not live.

   Hint: Consider using List.filter
 *)
let dce_block (lb:uid -> Liveness.Fact.t) 
              (ab:uid -> Alias.fact)
              (b:Ll.block) : Ll.block =
  let { insns; term } = b in
  
  let is_instruction_live (uid, insn) =
    let live_set = lb uid in
    let alias_map = ab uid in
    
    match insn with
    (* Call instructions are never dead - they may have side effects *)
    | Call _ -> true
    
    (* Store instructions: check if destination is live or may-alias *)
    | Store (_,_, dst) ->
      (match dst with
       (* Global operands: stores to globals are always kept *)
       | Gid _ -> true
       
       (* Local/Global identifiers: check liveness and alias info *)
       | Id id -> 
         let is_live = UidS.mem id live_set in
         let is_may_alias = 
           try
             match UidM.find id alias_map with
             | Alias.SymPtr.MayAlias -> true
             | _ -> false
           with Not_found -> false
         in
         is_live || is_may_alias
       
       (* Other operands (constants, etc.): use dummy identifier *)
       | _ -> 
         (* For non-identifier operands, we use a dummy approach
            Since we can't extract a meaningful identifier, we treat
            this as non-may-alias and not live, so the store is removed *)
         false)
    
    (* All other instructions: keep if the instruction's uid is live *)
    | _ -> UidS.mem uid live_set
  in
  
  let filtered_insns = List.filter is_instruction_live insns in
  { insns = filtered_insns; term = term }

let run (lg:Liveness.Graph.t) (ag:Alias.Graph.t) (cfg:Cfg.t) : Cfg.t =

  LblS.fold (fun l cfg ->
    let b = Cfg.block cfg l in

    (* compute liveness at each program point for the block *)
    let lb = Liveness.Graph.uid_out lg l in

    (* compute aliases at each program point for the block *)
    let ab = Alias.Graph.uid_in ag l in 

    (* compute optimized block *)
    let b' = dce_block lb ab b in
    Cfg.add_block l b' cfg
  ) (Cfg.nodes cfg) cfg

