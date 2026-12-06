import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Helpers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has

/-! # TcpLayerTopCloseArriveTextSpec: arrive_text on a non-receiving row -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveUnaSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTextSpec

section ConnText
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
export TcpLayerTier1 (hold_fin_cases)

/-- FIN outside the text-receiving states preserves the sender, clock and RTT.
A duplicate FIN in TIME-WAIT clears the timers while renewing TIME-WAIT. -/
theorem arrive_fin_nonreceiving_timer_frame (c : conn.Conn B E)
    (state : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck ∨ c.state = .TimeWait)
    (bounded : c.recv.next.val < seq.LIMIT.val) :
    ∃ final, arrive.Conn.arrive_fin iR iM eR eM c = ok final ∧
      final.state = c.state ∧ final.send = c.send ∧
      (final.timers.persist = c.timers.persist ∨ final.timers.persist = seq.FAR) ∧
      final.now = c.now ∧ final.rtt = c.rtt ∧
      (final.timers.retransmit = c.timers.retransmit ∨
        final.state = .TimeWait ∧ final.timers.retransmit = seq.FAR) := by
  obtain ⟨final, run, duplicate, fresh⟩ := arrive_fin_spec iR iM eR eM c bounded
  refine ⟨final, run, ?_⟩
  cases received : c.recv.fin with
  | false =>
    obtain ⟨next, nextValue, mask, deferred, sound, established, wait1, wait2, other⟩ := fresh received
    have same := other state
    exact ⟨by rw [same], by rw [same], Or.inl (by rw [same]),
      by rw [same], by rw [same], Or.inl (by rw [same])⟩
  | true =>
    obtain ⟨waiting, other⟩ := duplicate received
    by_cases timeWait : c.state = .TimeWait
    · obtain ⟨timers, same, retransmit, _, clear, _⟩ := waiting timeWait
      exact ⟨by rw [same, timeWait], by rw [same], Or.inr (by rw [same]; exact clear),
        by rw [same], by rw [same], Or.inr ⟨by rw [same], by rw [same]; exact retransmit⟩⟩
    · have same := other timeWait
      exact ⟨by rw [same], by rw [same], Or.inl (by rw [same]),
      by rw [same], by rw [same], Or.inl (by rw [same])⟩

/-- The actual nonreceiving text path includes FIN processing and the final
sequence-limit reset. A finite persist timer retains both sender cursors. -/
theorem arrive_text_nonreceiving_timer_spec (c : conn.Conn B E)
    (seg : arrive.Seg) (bytes : Slice U8)
    (state : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck ∨ c.state = .TimeWait)
    (bounded : c.recv.next.val < seq.LIMIT.val) :
    ∃ final, arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final ∧
      (final.timers.persist = c.timers.persist ∨ final.timers.persist = seq.FAR) ∧
      (final.timers.persist ≠ seq.FAR →
        final.send.next = c.send.next ∧ final.send.una = c.send.una) ∧
      final.now = c.now ∧ final.rtt = c.rtt ∧
      (final.timers.retransmit = c.timers.retransmit ∨
        (final.state = .TimeWait ∧ final.timers.retransmit = seq.FAR) ∨
        (final.state = .Closed ∧ final.timers.retransmit = seq.FAR)) := by
  have stateRead : (match c.state with
      | .Closed => ok (conn.State.Closed, false) | .Listen => ok (conn.State.Listen, false)
      | .SynSent => ok (conn.State.SynSent, false) | .SynReceived => ok (conn.State.SynReceived, false)
      | .Established => ok (conn.State.Established, true) | .FinWait1 => ok (conn.State.FinWait1, true)
      | .FinWait2 => ok (conn.State.FinWait2, true) | .CloseWait => ok (conn.State.CloseWait, false)
      | .Closing => ok (conn.State.Closing, false) | .LastAck => ok (conn.State.LastAck, false)
      | .TimeWait => ok (conn.State.TimeWait, false)) = ok (c.state, false) := by
    rcases state with same | same | same | same <;> rw [same]
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  obtain ⟨position, lifted, positionValue⟩ := ok_of_spec
    (lift_seq_spec c.recv.next seg.seq (by rw [limit] at bounded; omega))
  have positionBound : position.val ≤ c.recv.next.val + 2 ^ 31 := by
    rw [positionValue]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  have synBound : (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)).val ≤ 1 := by
    cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> decide
  obtain ⟨textPosition, added, textValue⟩ := add_ok position
    (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8))
    (by rw [u64_max_eq]; rw [limit] at bounded; omega)
  have pending : ∃ next : conn.Conn B E,
      (if (seg.flags &&& arrive.FIN) != 0#u8 then
        if c.recv.fin || (c.recv.next < c.recv.edge) then arrive.Conn.arrive_fin iR iM eR eM c
        else ok { c with incarnation.ack_owed := true }
       else ok c) = ok next ∧
      next.state = c.state ∧ next.send = c.send ∧
      (next.timers.persist = c.timers.persist ∨ next.timers.persist = seq.FAR) ∧
      next.now = c.now ∧ next.rtt = c.rtt ∧
      (next.timers.retransmit = c.timers.retransmit ∨
        next.state = .TimeWait ∧ next.timers.retransmit = seq.FAR) := by
    by_cases fin : (seg.flags &&& arrive.FIN) != 0#u8
    · by_cases room : c.recv.fin || (c.recv.next < c.recv.edge)
      · obtain ⟨next, run, sameState, sender, timer, clock, rtt, retransmit⟩ :=
          arrive_fin_nonreceiving_timer_frame iR iM eR eM c state bounded
        exact ⟨next, by simp only [fin, room, ↓reduceIte, run], sameState, sender, timer, clock, rtt, retransmit⟩
      · exact ⟨{ c with incarnation.ack_owed := true },
          by simp only [fin, room, Bool.false_eq_true, ↓reduceIte], rfl, rfl, Or.inl rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨c, by simp only [fin, Bool.false_eq_true, ↓reduceIte], rfl, rfl, Or.inl rfl, rfl, rfl, Or.inl rfl⟩
  obtain ⟨next, pendingRun, sameState, sender, timer, clock, rtt, retransmit⟩ := pending
  have execute : arrive.Conn.arrive_text iR iM eR eM c seg bytes =
      (if next.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM next else ok next) := by
    unfold arrive.Conn.arrive_text
    refine (congrArg (fun result => Std.bind result _)
      (?_ : _ = ok (c.state, false))).trans ?_
    · exact stateRead
    simp only [bind_ok, uncurry_apply_pair, lifted, TcpLayerHas.has_eq, lift, added,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have unchanged : ({ c with incarnation.state := c.state } : conn.Conn B E) = c := by cases c; rfl
    simp only [unchanged, bind_ok, uncurry_apply_pair, TcpLayerHas.has_eq, Bool.and_true, pendingRun]
  by_cases reset : next.recv.next >= seq.LIMIT
  · have notSynReceived : next.state ≠ .SynReceived := by
      rw [sameState]
      rcases state with same | same | same | same <;> rw [same] <;> intro impossible <;> cases impossible
    obtain ⟨mask, run, deferred, sound⟩ := reset_sync_spec iR iM eR eM next notSynReceived
    have completed : ∃ final, arrive.Conn.reset iR iM eR eM next = ok final ∧
        final.now = next.now ∧ final.rtt = next.rtt ∧
        final.state = .Closed ∧ final.timers = conn.Timers.NONE :=
      ⟨_, run, rfl, rfl, rfl, rfl⟩
    obtain ⟨final, resetRun, resetClock, resetRtt, resetState, resetTimers⟩ := completed
    refine ⟨final, by rw [execute]; simp only [reset, ↓reduceIte]; exact resetRun,
      Or.inr (by simp [resetTimers, conn.Timers.NONE]), ?_,
      resetClock.trans clock, resetRtt.trans rtt,
      Or.inr (Or.inr ⟨resetState, by simp [resetTimers, conn.Timers.NONE]⟩)⟩
    intro finite
    exact False.elim (finite (by simp [resetTimers, conn.Timers.NONE]))
  · exact ⟨next, by rw [execute]; simp only [reset, Bool.false_eq_true, ↓reduceIte],
      timer, (fun _ => by rw [sender]; exact ⟨rfl, rfl⟩), clock, rtt, retransmit.imp_right Or.inl⟩

theorem arrive_text_nonreceiving_frame_spec (c : conn.Conn B E)
    (seg : arrive.Seg) (bytes : Slice U8)
    (state : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck ∨ c.state = .TimeWait)
    (bounded : c.recv.next.val < seq.LIMIT.val) :
    ∃ final, arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final ∧
      (final.timers.persist = c.timers.persist ∨ final.timers.persist = seq.FAR) ∧
      (final.timers.persist ≠ seq.FAR →
        final.send.next = c.send.next ∧ final.send.una = c.send.una) := by
  obtain ⟨final, run, timer, sender, _⟩ :=
    arrive_text_nonreceiving_timer_spec iR iM eR eM c seg bytes state bounded
  exact ⟨final, run, timer, sender⟩

end ConnText

#print axioms arrive_fin_nonreceiving_timer_frame

#print axioms arrive_text_nonreceiving_timer_spec

#print axioms arrive_text_nonreceiving_frame_spec

end TcpLayerTopCloseArriveTextSpec
