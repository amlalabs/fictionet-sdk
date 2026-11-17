import LinkInitial
import Table
import Queue

open Aeneas Aeneas.Std Result fictionet_engine_link

namespace LinkNeighbor

def nud : neighbor.Nud → LinkEngineSpec.Nud
  | .Incomplete => .incomplete
  | .Reachable => .reachable
  | .Stale => .stale
  | .Delay => .delay
  | .Probe => .probe

def view {B : Type} {Q : Usize} (packet : B → LinkEngineSpec.Packet6)
    (key : Array U8 16#usize) (entry : neighbor.Neighbor B Q)
    (queued : List B) : LinkEngineSpec.Neighbor :=
  { address := LinkAddress.address key
    mac := entry.mac.map LinkInitial.mac
    isRouter := entry.is_router
    nud := nud entry.nud
    due := entry.due.val
    probes := entry.probes.val
    source := LinkAddress.address entry.source
    queue := queued.map packet
    lastUsed := entry.last_used.val
    confirmedAt := entry.confirmed_at.val }

def rowKeys {B : Type} {N Q : Usize} (rows : fictionet_core.table.Table
    (Array U8 16#usize) (neighbor.Neighbor B Q) N) : List (Array U8 16#usize) :=
  rows.rows.val.filterMap (fun row => row.map Prod.fst)

def Represents {B : Type} {N Q : Usize} (packet : B → LinkEngineSpec.Packet6)
    (store : neighbor.Neighbors B N Q) (neighbors : List LinkEngineSpec.Neighbor) : Prop :=
  ∃ keys : List (Array U8 16#usize),
    QueueProofs.Holds store.order keys ∧ keys.Nodup ∧
    (rowKeys store.rows).Perm keys ∧
    List.Forall₂ (fun key n => ∃ entry queued,
      (key, entry) ∈ store.rows.rows.val.filterMap id ∧
      QueueProofs.Holds entry.queue queued ∧ n = view packet key entry queued)
      keys neighbors

theorem new_refines (B : Type) (N Q : Usize) (packet : B → LinkEngineSpec.Packet6) :
    ∃ store, neighbor.Neighbors.new B N Q = ok store ∧ Represents packet store [] := by
  obtain ⟨rows, hr, hre⟩ := TableProofs.new_spec (Array U8 16#usize)
    (neighbor.Neighbor B Q) N
  obtain ⟨order, ho, hoe⟩ := QueueProofs.new_spec (Array U8 16#usize) N
  refine ⟨{ rows, order }, ?_, ⟨[], hoe, by simp, ?_, by simp⟩⟩
  · simp [neighbor.Neighbors.new, hr, ho]
  · simp [rowKeys, hre]

end LinkNeighbor

#print axioms LinkNeighbor.new_refines
