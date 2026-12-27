import TcpLayer.Inv.PathRetry.Def
import TcpLayer.Inv.PathRetry.Pending
import TcpLayer.Lemmas.Flight.Cut

/-! # What a resend leaves selectable

From `CutOrigin`: a position the planner may select after `[start, finish)`
was resent could be selected before and is outside the range, and the
pending mark stays on a packet boundary. Two cases of the mark: kept or
cleared (`Flight::retransmitted`), or moved to the end of the packet resent
in part (`Flight::repaired`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerFlight (CutOrigin)

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {E : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- A position in a group longer than the MSS: the group it came from was as long. -/
theorem CutOrigin.large {law : PoolProofs.Lawful eR eM} {before after : flight.Flight E}
    {start finish mss pos i : Nat}
    (cut : CutOrigin law before after start finish) (short : finish - start ≤ mss)
    (present : i < after.len.val)
    (low : (flightGroupAt law after i).1 ≤ pos) (high : pos < (flightGroupAt law after i).2.1)
    (large : mss < (flightGroupAt law after i).2.2) :
    Selectable law before mss pos ∧ (pos < start ∨ finish ≤ pos) := by
  rcases cut i present with ⟨k, old, lo, hi, len, _, side⟩ |
    ⟨k, a, b, old, la, ag, gb, bp, _, _, len, side⟩ | ⟨_, _, len⟩ | ⟨_, _, _, len, _⟩
  · exact ⟨⟨k, old, by omega, by omega, Or.inl (by omega)⟩, by omega⟩
  · exact ⟨⟨k, old, by omega, by omega, Or.inl (by omega)⟩, by omega⟩
  · omega
  · omega

/-- A position below a mark the resend kept: the mark was in the group it came from. -/
theorem CutOrigin.marked_kept {law : PoolProofs.Lawful eR eM} {before after : flight.Flight E}
    {start finish mss pos i : Nat}
    (cut : CutOrigin law before after start finish)
    (same : after.pending_packet_end = before.pending_packet_end)
    (uncovered : ¬ (start < before.pending_packet_end.val ∧
      before.pending_packet_end.val ≤ finish))
    (present : i < after.len.val)
    (low : (flightGroupAt law after i).1 ≤ pos) (high : pos < (flightGroupAt law after i).2.1)
    (markSet : after.pending_packet_end.val ≠ 0)
    (afterStart : (flightGroupAt law after i).1 < after.pending_packet_end.val)
    (beforeEnd : after.pending_packet_end.val ≤ (flightGroupAt law after i).2.1)
    (belowMark : pos < after.pending_packet_end.val) :
    Selectable law before mss pos ∧ (pos < start ∨ finish ≤ pos) := by
  rw [same] at markSet afterStart beforeEnd belowMark
  rcases cut i present with ⟨k, old, lo, hi, _, _, side⟩ |
    ⟨k, a, b, old, la, ag, gb, bp, _, _, _, side⟩ | ⟨sl, sh, _⟩ | ⟨_, _, _, _, none⟩
  · exact ⟨⟨k, old, by omega, by omega, Or.inr ⟨markSet, by omega, by omega, belowMark⟩⟩,
      by omega⟩
  · exact ⟨⟨k, old, by omega, by omega, Or.inr ⟨markSet, by omega, by omega, belowMark⟩⟩,
      by omega⟩
  · exact (uncovered ⟨by omega, by omega⟩).elim
  · rw [same] at none
    exact (markSet none).elim

/-- A position below a mark the repair set at the end `b` of the packet it
resent in part: it is in the rest of that packet, which the planner had chosen. -/
theorem CutOrigin.marked_packet {law : PoolProofs.Lawful eR eM} {before after : flight.Flight E}
    {start finish mss pos i b : Nat}
    (cut : CutOrigin law before after start finish) (positive : start < finish)
    (mark : after.pending_packet_end.val = b) (rest : finish < b)
    (chosen : ∀ pos, finish ≤ pos → pos < b → Selectable law before mss pos)
    (present : i < after.len.val)
    (low : (flightGroupAt law after i).1 ≤ pos)
    (beforeEnd : after.pending_packet_end.val ≤ (flightGroupAt law after i).2.1)
    (belowMark : pos < after.pending_packet_end.val) :
    Selectable law before mss pos ∧ (pos < start ∨ finish ≤ pos) := by
  rw [mark] at beforeEnd belowMark
  have past : finish ≤ pos := by
    rcases cut i present with ⟨_, _, _, _, _, _, side⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, side⟩ | ⟨_, sh, _⟩ | ⟨_, _, _, _, none⟩ <;> omega
  exact ⟨chosen pos past belowMark, Or.inr past⟩

/-- The mark after a resend that kept or cleared it. -/
theorem PendingWf.after_cut_kept {law : PoolProofs.Lawful eR eM} {before after : flight.Flight E}
    {max start finish : Nat}
    (wf : PendingWf law before max) (cut : CutOrigin law before after start finish)
    (mark : after.pending_packet_end = 0#u64 ∨
      (after.pending_packet_end = before.pending_packet_end ∧
        ¬ (start < before.pending_packet_end.val ∧ before.pending_packet_end.val ≤ finish))) :
    PendingWf law after max := by
  rcases mark with whole | ⟨same, uncovered⟩
  · exact .of_unmarked whole
  refine ⟨by rw [same]; exact wf.le_max, ?_⟩
  intro i present afterStart beforeEnd
  rw [same] at afterStart beforeEnd ⊢
  rcases cut i present with ⟨k, old, lo, hi, len, boundary, _⟩ |
    ⟨k, a, b, old, la, ag, gb, bp, width, boundary, _, _⟩ | ⟨sl, sh, _⟩ | ⟨_, _, _, _, unmarked⟩
  · have marked := wf.aligned k old (by omega) (by omega)
    rw [len]
    exact dvd_gap marked boundary beforeEnd hi
  · have marked := wf.aligned k old (by omega) (by omega)
    have atEnd := boundary_eq marked boundary width (by omega) (by omega) bp
    have none : (flightGroupAt law after i).2.1 - before.pending_packet_end.val = 0 := by omega
    rw [none]
    exact Nat.dvd_zero _
  · exact (uncovered ⟨by omega, by omega⟩).elim
  · rw [same] at unmarked
    omega

/-- The mark after a repair that set it at the end `b` of the packet it
resent in part, a packet boundary of the old group `k0`. -/
theorem PendingWf.after_cut_packet {law : PoolProofs.Lawful eR eM}
    {before after : flight.Flight E} {iss una max textBound start finish b k0 : Nat}
    (flightWf : FlightWf law before iss una max textBound)
    (cut : CutOrigin law before after start finish)
    (mark : after.pending_packet_end.val = b) (rest : finish < b)
    (source : k0 < before.len.val)
    (inside : (flightGroupAt law before k0).1 < b)
    (within : b ≤ (flightGroupAt law before k0).2.1)
    (boundary : (flightGroupAt law before k0).2.2 ∣ ((flightGroupAt law before k0).2.1 - b)) :
    PendingWf law after max := by
  have bound := flightWf.groups_wf k0 source
  dsimp only [PacketGroupWf] at bound
  refine ⟨by rw [mark]; omega, ?_⟩
  intro i present afterStart beforeEnd
  rw [mark] at afterStart beforeEnd ⊢
  rcases cut i present with ⟨k, old, lo, hi, len, cutAt, _⟩ |
    ⟨k, a, b', old, la, ag, gb, bp, width, pieceEnd, _, _⟩ | ⟨_, sh, _⟩ | ⟨_, _, _, _, unmarked⟩
  · have sameGroup : k = k0 :=
      group_unique flightWf old source (x := b) (by omega) (by omega) inside within
    subst sameGroup
    rw [len]
    exact dvd_gap boundary cutAt beforeEnd hi
  · have sameGroup : k = k0 :=
      group_unique flightWf old source (x := b) (by omega) (by omega) inside within
    subst sameGroup
    have atEnd := boundary_eq boundary pieceEnd width (by omega) (by omega) bp
    have none : (flightGroupAt law after i).2.1 - b = 0 := by omega
    rw [none]
    exact Nat.dvd_zero _
  · omega
  · omega

end TcpLayerPathRetry
