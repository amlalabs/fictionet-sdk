import Batteries.Tactic.OpenPrivate
import StackProofs.Top.Glue.PollNetTraceUdpSentIpPosition

set_option autoImplicit false

open Aeneas Aeneas.Std
open private filtered_item_at_its_rank from StackProofs.Top.Glue.PollTransportIpUnitOrder

namespace StackGlue.Poll

/-- Read the accepted ordinal of a written crossing item at its exact finish rank. -/
theorem UdpEndsRead.sent_at_written_item {accepted : List PublicUdpOrdinalEntry}
    {ended : List (Nat × UdpOutcome)} {crossed : List PublicUdpHistoryItem}
    (reads : UdpEndsRead accepted ended crossed) {index : Nat}
    {request : fictionet_interface_datagrams.IpSend U32 Unit} {wire : List U8}
    (found : crossed[index]? = some (.down (.unit request wire))) :
    ∃ id entry,
      ended[((crossed.take index).filterMap PublicUdpHistoryItem.finish).length]? =
        some (id, .sent wire) ∧
      accepted[id]? = some entry ∧ (UdpOutcome.sent wire).Shown entry.accepted (.written request wire) := by
  let rank := ((crossed.take index).filterMap PublicUdpHistoryItem.finish).length
  have finishAt : (crossed.filterMap PublicUdpHistoryItem.finish)[rank]? =
      some (.written request wire) := filtered_item_at_its_rank _ found rfl
  have rankInside : rank < ended.length := by
    rw [List.Forall₂.length_eq reads]
    exact (List.getElem?_eq_some_iff.mp finishAt).1
  cases readOutcome : ended[rank] with
  | mk id outcome =>
    have outcomeAt : ended[rank]? = some (id, outcome) := by
      rw [List.getElem?_eq_getElem rankInside, readOutcome]
    obtain ⟨entry, finish, acceptedAt, readFinish, shown⟩ := reads.at_ outcomeAt
    have sameFinish : finish = .written request wire := Option.some.inj (readFinish.symm.trans finishAt)
    subst finish
    cases shown with
    | sent destination source permitted acquiring ends encodes =>
      exact ⟨id, entry, outcomeAt, acceptedAt, .sent destination source permitted acquiring ends encodes⟩


/-- Read the accepted ordinal of a unit in an appended turn at its index in
the full crossing, keeping the rank of earlier finishing items. -/
theorem UdpEndsRead.sent_of_appended_unit {accepted : List PublicUdpOrdinalEntry}
    {ended : List (Nat × UdpOutcome)} {earlier items : List PublicUdpHistoryItem}
    (reads : UdpEndsRead accepted ended (earlier ++ items))
    {request : fictionet_interface_datagrams.IpSend U32 Unit} {wire : List U8}
    (wrote : (request, wire) ∈ Machines.Calls.writtenUnitsDown items) :
    ∃ localIndex id entry,
      items[localIndex]? = some (.down (.unit request wire)) ∧
      ended[((earlier ++ items.take localIndex).filterMap PublicUdpHistoryItem.finish).length]? =
        some (id, .sent wire) ∧
      accepted[id]? = some entry ∧ (UdpOutcome.sent wire).Shown entry.accepted (.written request wire) := by
  unfold Machines.Calls.writtenUnitsDown at wrote
  obtain ⟨item, inDowns, asUnit⟩ := List.mem_filterMap.mp wrote
  have unitIn : Machines.Calls.Item.unit request wire ∈ Machines.Calls.downs items := by
    cases item <;> simp_all
  unfold Machines.Calls.downs at unitIn
  obtain ⟨event, inItems, asDown⟩ := List.mem_filterMap.mp unitIn
  have eventIn : Machines.Calls.Ev.down (.unit request wire) ∈ items := by
    cases event <;> simp_all [Machines.Calls.Ev.asDown]
  obtain ⟨localIndex, localAt⟩ := List.getElem?_of_mem eventIn
  have fullAt : (earlier ++ items)[earlier.length + localIndex]? = some (.down (.unit request wire)) := by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact localAt
  obtain ⟨id, entry, outcomeAt, acceptedAt, shown⟩ := reads.sent_at_written_item fullAt
  rw [List.take_length_add_append] at outcomeAt
  exact ⟨localIndex, id, entry, localAt, outcomeAt, acceptedAt, shown⟩

#print axioms UdpEndsRead.sent_at_written_item
#print axioms UdpEndsRead.sent_of_appended_unit

end StackGlue.Poll
