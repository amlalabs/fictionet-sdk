import TcpLayer.Lemmas.PathRetry.Sent
import TcpLayer.Lemmas.PathRetry.Cut

/-! # The path retry across a resend

`SentKeeps` and the pending mark's place for the two table writers of a
resend: `Flight::retransmitted` (a timer or loss-recovery resend) and
`Flight::repaired` (a path repair of part or all of one stored packet). Both
read the table through the group origins in `TcpLayer.Lemmas.Flight.Cut`.

A resend no longer than the MSS leaves no position of its own selectable. A
path repair that stops inside a packet leaves the rest of that packet
selectable: the planner had chosen the packet, so the rest could be selected
before. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerFlight (CutOrigin RepairedCut RetransmittedCut)

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {E : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `SentKeeps` and the pending mark after `Flight::retransmitted` resent
`[start, finish)`, no longer than the MSS. -/
theorem RetransmittedCut.sentKeeps {law : PoolProofs.Lawful eR eM}
    {before after : flight.Flight E} {una mss max start finish : Nat}
    (cut : RetransmittedCut law before after start finish)
    (pending : PendingWf law before max) (short : finish - start ≤ mss)
    (marked : before.pending_packet_end ≠ 0#u64 → before.retry_end ≠ 0#u64) :
    SentKeeps law before after una mss start finish ∧ PendingWf law after max := by
  refine ⟨⟨?_, ?_, ?_⟩, pending.after_cut_kept cut.groups cut.mark⟩
  · intro pos _ selectable
    obtain ⟨i, present, low, high, why⟩ := selectable
    rcases why with large | ⟨markSet, afterStart, beforeEnd, belowMark⟩
    · exact CutOrigin.large cut.groups short present low high large
    · rcases cut.mark with cleared | ⟨same, uncovered⟩
      · rw [cleared] at markSet
        exact (markSet rfl).elim
      · exact CutOrigin.marked_kept cut.groups same uncovered present low high markSet afterStart
          beforeEnd belowMark
  · intro partial_
    rcases cut.running with sameEnd | ⟨_, cleared⟩
    · rw [sameEnd]
      apply marked
      rcases cut.mark with cleared | ⟨same, _⟩
      · exact (partial_ cleared).elim
      · rw [← same]
        exact partial_
    · exact (partial_ cleared).elim
  · intro active
    rcases cut.running with sameEnd | ⟨stopped, _⟩
    · rw [sameEnd] at active
      exact active
    · exact (active stopped).elim

/-- `SentKeeps` and the pending mark after `Flight::repaired` resent
`[start, finish)` out of the packet the planner chose: one in a group longer
than the MSS, or the rest of a packet repaired in part before. -/
theorem RepairedCut.sentKeeps {law : PoolProofs.Lawful eR eM}
    {before after : flight.Flight E} {iss sndUna maxBound textBound una mss start finish : Nat}
    (cut : RepairedCut law before after start finish)
    (flightWf : FlightWf law before iss sndUna maxBound textBound)
    (pending : PendingWf law before maxBound)
    (positive : start < finish) (short : finish - start ≤ mss)
    (active : before.retry_end ≠ 0#u64)
    (chosen : ∃ i, i < before.len.val ∧ (flightGroupAt law before i).1 ≤ start ∧
      finish ≤ (flightGroupAt law before i).2.1 ∧
      (mss < (flightGroupAt law before i).2.2 ∨
        (before.pending_packet_end.val ≠ 0 ∧
          (flightGroupAt law before i).1 < before.pending_packet_end.val ∧
          before.pending_packet_end.val ≤ (flightGroupAt law before i).2.1 ∧
          finish ≤ before.pending_packet_end.val))) :
    SentKeeps law before after una mss start finish ∧ PendingWf law after maxBound := by
  rcases cut.mark with cleared | ⟨k, a, b, old, mark, rest, _, _, bG, width, boundary⟩
  · refine ⟨⟨?_, fun partial_ => (partial_ cleared).elim, fun _ => active⟩, .of_unmarked cleared⟩
    intro pos _ selectable
    obtain ⟨i, present, low, high, why⟩ := selectable
    rcases why with large | ⟨markSet, _, _, _⟩
    · exact CutOrigin.large cut.groups short present low high large
    · rw [cleared] at markSet
      exact (markSet rfl).elim
  · obtain ⟨i, source, lo, hi, why⟩ := chosen
    have sameGroup : i = k :=
      group_unique flightWf source old (x := finish) (by omega) hi (by omega) (by omega)
    subst sameGroup
    have selected : ∀ pos, finish ≤ pos → pos < b → Selectable law before mss pos := by
      intro pos past below
      refine ⟨i, source, by omega, by omega, ?_⟩
      rcases why with large | ⟨markSet, afterStart, beforeEnd, upTo⟩
      · exact Or.inl large
      · have aligned := pending.aligned i source afterStart beforeEnd
        have reach : b ≤ before.pending_packet_end.val := by
          by_contra inside
          have atEnd := boundary_eq aligned boundary width (by omega) (by omega) bG
          omega
        exact Or.inr ⟨markSet, afterStart, beforeEnd, by omega⟩
    refine ⟨⟨?_, ?_, fun _ => active⟩,
      PendingWf.after_cut_packet flightWf cut.groups mark rest source (by omega) bG boundary⟩
    · intro pos _ selectable
      obtain ⟨j, present, low, high, why⟩ := selectable
      rcases why with large | ⟨_, _, beforeEnd, belowMark⟩
      · exact CutOrigin.large cut.groups short present low high large
      · exact CutOrigin.marked_packet cut.groups positive mark rest selected present low beforeEnd belowMark
    · intro _
      rcases cut.running with sameEnd | ⟨_, cleared⟩
      · rw [sameEnd]
        exact active
      · have none : after.pending_packet_end.val = 0 := by rw [cleared]; rfl
        omega

end TcpLayerPathRetry
