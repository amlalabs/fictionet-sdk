import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOrdinaryEmit
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressRetried

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

def PublicUdpOrdinalEntry.waitOrdinary (entry : PublicUdpOrdinalEntry) (hop : U128) : PublicUdpOrdinalEntry :=
  { entry with queued := entry.queued.map fun
      | .ordinary i pos packet => .ordinary i pos (udpPacketWaiting packet hop)
      | other => other }

private theorem waits_ordinary_entry {entry : PublicUdpOrdinalEntry} {i : Usize} {packet : Udp.Host.PendingSend}
    (read : entry.ordinaryEntry = some (i, packet)) (hop : U128) :
    (entry.waitOrdinary hop).ordinaryEntry = some (i, udpPacketWaiting packet hop) ∧
    entry.sourceEntry = none ∧ (entry.waitOrdinary hop).sourceEntry = none := by
  cases entry with
  | mk accepted acceptedPos queued owed =>
    cases queued with
    | none => cases read
    | some position =>
      cases position with
      | source => cases read
      | ordinary slot pos p =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp (Option.some.inj read)
        exact ⟨rfl, rfl, rfl⟩

theorem PublicUdpOrdinalAlignment.ordinary_head_waits
    {ledger : List PublicUdpOrdinalEntry} {history after : PublicSourceHistory}
    {tagged earlier later : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    {slot : Usize} {packet : Udp.Host.PendingSend} (hop : U128)
    (split : tagged = earlier ++ (slot, packet) :: later) (first : pendingAtRow slot earlier = [])
    (sources : after.entries = history.entries.map (·.settled))
    (owed : after.refusal = history.refusal) (sends : after.log.sends = history.log.sends) :
    ∃ (id : Nat) (entry : PublicUdpOrdinalEntry) (next : List PublicUdpOrdinalEntry),
      ledger[id]? = some entry ∧ entry.ordinaryAt slot = some packet ∧
      (∀ (j : Nat) (prior : PublicUdpOrdinalEntry), j < id → ledger[j]? = some prior → prior.ordinaryAt slot = none) ∧
      PublicUdpOrdinalAlignment next after (earlier ++ (slot, udpPacketWaiting packet hop) :: later) ∧
      next[id]? = some (entry.waitOrdinary hop) ∧ next.length = ledger.length ∧
      (∀ j : Nat, j ≠ id → next[j]? = ledger[j]?.map (PublicUdpOrdinalEntry.mapSource PublicSourceEntry.settled)) := by
  obtain ⟨before, entry, rest, sameList, pre, selected, post⟩ := publicUdpOrdinaryLedger_split (aligned.ordinary.trans split)
  have baseAt : ledger[before.length]? = some entry := by
    rw [sameList, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have beforeNone : before.filterMap (PublicUdpOrdinalEntry.ordinaryAt slot) = [] := by
    rw [← pre, pendingAtRow, List.filterMap_filterMap] at first
    exact first
  have ⟨phase, _, length, get⟩ := aligned.source_frame PublicSourceEntry.settled
    (fun e => ⟨e.settled_occ, e.settled_pos⟩) sources owed sends
  obtain ⟨waiting, oldSource, waitingSource⟩ := waits_ordinary_entry selected hop
  let settle := PublicUdpOrdinalEntry.mapSource PublicSourceEntry.settled
  let next := (ledger.map settle).set before.length (entry.waitOrdinary hop)
  have phaseSplit : ledger.map (PublicUdpOrdinalEntry.mapSource PublicSourceEntry.settled) =
      before.map settle ++ settle entry :: rest.map settle := by rw [sameList, List.map_append, List.map_cons]
  have nextSplit : next = before.map settle ++ entry.waitOrdinary hop :: rest.map settle := by
    unfold next
    rw [show ledger.map settle = _ from phaseSplit, List.set_append_right _ _ (by rw [List.length_map]),
      List.length_map, Nat.sub_self]
    rfl
  have oldSource' : (settle entry).sourceEntry = none := by simp [settle, oldSource]
  refine ⟨before.length, entry, next, baseAt, by simp [PublicUdpOrdinalEntry.ordinaryAt, selected], ?_,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j prior inside read
    rw [sameList, List.getElem?_append_left inside] at read
    exact List.forall_none_of_filterMap_eq_nil beforeNone prior (List.mem_iff_getElem?.mpr ⟨j, read⟩)
  · rw [nextSplit, List.filterMap_append, List.filterMap_cons, waitingSource]
    rw [← phase.sources, phaseSplit, List.filterMap_append, List.filterMap_cons, oldSource']
  · rw [nextSplit, List.filterMap_append, List.filterMap_cons, waiting]
    simp only [settle, List.filterMap_map, Function.comp_def, PublicUdpOrdinalEntry.mapSource_ordinary, pre, post]
  · rw [nextSplit, List.filterMap_append, List.filterMap_cons, ← phase.owed, phaseSplit, List.filterMap_append, List.filterMap_cons]
    rfl
  · rw [nextSplit, List.map_append, List.map_cons, ← phase.sends, phaseSplit, List.map_append, List.map_cons]
    rfl
  · exact List.getElem?_set_self (by simpa only [List.length_map] using (List.getElem?_eq_some_iff.mp baseAt).1)
  · exact List.length_set.trans length
  · exact fun j differs => (List.getElem?_set_ne differs.symm).trans (get j)

#print axioms PublicUdpOrdinalAlignment.ordinary_head_waits
end StackGlue.Poll
