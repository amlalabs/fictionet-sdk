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
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Lemmas.Arrive.Text.NoText
import TcpLayer.Effect.Conn.TimersNone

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
  have takes : TcpEffect.takesText c.incarnation.state = false := by
    rcases state with same | same | same | same <;>
      (change c.incarnation.state = _ at same; rw [same]; rfl)
  have pending : ∃ next : conn.Conn B E,
      (∀ textPos : U64, TcpEffect.ArriveTextFin iR iM eR eM c seg textPos
        (TcpEffect.takesText c.incarnation.state) true next) ∧
      next.state = c.state ∧ next.send = c.send ∧
      (next.timers.persist = c.timers.persist ∨ next.timers.persist = seq.FAR) ∧
      next.now = c.now ∧ next.rtt = c.rtt ∧
      (next.timers.retransmit = c.timers.retransmit ∨
        next.state = .TimeWait ∧ next.timers.retransmit = seq.FAR) := by
    by_cases fin : (seg.flags &&& arrive.FIN) != 0#u8
    · have readFin : arrive.has seg.flags arrive.FIN = ok true := by rw [TcpLayerHas.has_eq, fin]
      by_cases room : c.recv.fin || (c.recv.next < c.recv.edge)
      · obtain ⟨next, run, sameState, sender, timer, clock, rtt, retransmit⟩ :=
          arrive_fin_nonreceiving_timer_frame iR iM eR eM c state bounded
        have pending : c.incarnation.recv.fin = true ∨ c.incarnation.recv.next < c.incarnation.recv.edge := by
          simpa only [Bool.or_eq_true, decide_eq_true_eq] using room
        exact ⟨next, fun _ => .arrived readFin rfl pending run, sameState, sender, timer, clock, rtt,
          retransmit⟩
      · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at room
        exact ⟨{ c with incarnation.ack_owed := true },
          fun _ => .acked readFin rfl room.1 (Nat.le_of_not_lt room.2),
          rfl, rfl, Or.inl rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨c, fun _ => .kept (TcpLayerHas.has_eq _ _) (Or.inl (Bool.eq_false_iff.mpr fin)),
        rfl, rfl, Or.inl rfl, rfl, rfl, Or.inl rfl⟩
  obtain ⟨next, pendingRun, sameState, sender, timer, clock, rtt, retransmit⟩ := pending
  have execute : ∀ final, TcpEffect.ArriveTextLimit iR iM eR eM next final →
      arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final := fun final limitRun =>
    TcpLayerArriveNoText.arrive_text_no_text iR iM eR eM c seg bytes takes bounded pendingRun limitRun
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
    refine ⟨final, execute final (.reset reset resetRun),
      Or.inr (by simp [resetTimers, conn.Timers.NONE_eq]), ?_,
      resetClock.trans clock, resetRtt.trans rtt,
      Or.inr (Or.inr ⟨resetState, by simp [resetTimers, conn.Timers.NONE_eq]⟩)⟩
    intro finite
    exact False.elim (finite (by simp [resetTimers, conn.Timers.NONE_eq]))
  · exact ⟨next, execute next (.below (Nat.lt_of_not_le reset)),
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
