import TcpLayer.Effect.Output.Tick
import TcpLayer.Lemmas.Timers.Burst.Rows.IdleDueBurst
import TcpLayer.Lemmas.Timers.Burst.Rows.RetransmitTimeoutBurst

/-! # The retransmission stage of `tick` and the row's burst measure

`tick_retransmit_burst`: the stage never raises the burst. Its timer had come, so it counts less after. The end of an
ECN hold sets the timer again, and runs it at once when it is due. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopTimersBurstSent (timerReached_of_not)

set_option autoImplicit false

namespace TcpLayerTopTimersBurstRows

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {now : U64} {row after : conn.Conn B E}

/-- What the retransmission stage reads of a row: its estimator, its cursors, its user timeout and no deferral mark. -/
structure RetryReady (now : U64) (row : conn.Conn B E) : Prop where
  config : (RttProofs.config row.incarnation.rtt_config).Valid
  bounded : (RttProofs.tcp row.incarnation.rtt).Bounded
  minimum : 1000 ≤ row.incarnation.rtt_config.minimum.val
  cap : ∀ cap, (RttProofs.config row.incarnation.rtt_config).maximum = some cap → row.incarnation.rtt.rto.val ≤ cap
  floor : 1000 ≤ row.incarnation.rtt.rto.val
  ordered : row.incarnation.send.next.val ≤ row.incarnation.send.max.val
  covered : UserTimeoutCovered row now
  clear : row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val = 0

theorem RetryReady.sent (ready : RetryReady now row) (flat : row.incarnation.send.max = row.incarnation.send.una) :
    row.incarnation.send.next.val ≤ row.incarnation.send.una.val :=
  ready.ordered.trans_eq (congrArg UScalar.val flat)

/-- What the stage leaves: a burst no higher, no mark, and the wait for a window in order. -/
structure RetryDone (now : U64) (row after : conn.Conn B E) : Prop where
  clear : after.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val = 0
  burst : rowBurstLe now row after
  waits : after.incarnation.timers.persist = seq.FAR ∨
    after.incarnation.state = row.incarnation.state ∧ 1000 ≤ after.incarnation.rtt.rto.val ∧
      (after.incarnation.send.max = after.incarnation.send.una →
        after.incarnation.send.next.val ≤ after.incarnation.send.una.val)

private theorem timeout_burst (ready : RetryReady now row)
    (due : seq.reached row.incarnation.timers.retransmit now = ok true)
    (run : output.Conn.retransmit_timeout iR iM eR eM row now = ok after) : RetryDone now row after := by
  have reached := (TcpLayerTier1.reached_iff _ now true due).mp rfl
  have one : timerReached row.incarnation.timers.retransmit now = 1 := ite_eq_left reached.symm
  rcases retransmit_timeout_burst iR iM eR eM now row after ready.config ready.bounded ready.minimum ready.cap
    ready.ordered ready.covered ready.clear reached run with
    stopped | ⟨answers, mark, state, reopen, timeWait, idle, ack, stops, floor, probes, sent⟩
  · exact ⟨stopped.clear, stopped.burst ready.clear (.inl one),
      .inl (by rw [stopped.timers, conn.Timers.NONE_eq])⟩
  · have clear := mark.trans ready.clear
    exact ⟨clear, rowBurstLe_of_ticking_lt answers.le (tickingCount_lt ready.clear clear state reopen.2 timeWait idle
      ack probes (.inl ⟨stops, one⟩)), .inr ⟨state, floor, sent⟩⟩

/-- The end of an ECN hold keeps the row ready, and what it counts but the retransmission timer. -/
private theorem released_burst (ready : RetryReady now row) {deadline reduced : U64}
    (due : seq.reached row.incarnation.timers.retransmit now = ok true)
    (refresh : conn.Conn.refresh_cold_mask iR iM eR eM (TcpEffect.tickEcnReleased row deadline reduced) = ok after) :
    RetryReady now after ∧ RetryDone now row after ∧ after.incarnation.timers.retransmit = deadline := by
  have reached := (TcpLayerTier1.reached_iff _ now true due).mp rfl
  have one : timerReached row.incarnation.timers.retransmit now = 1 := ite_eq_left reached.symm
  obtain ⟨shape, mark⟩ := refresh_cold_mask_spec iR iM eR eM _ after refresh
  generalize after.cold_mask = mask at shape mark
  subst shape
  have clear : mask.val &&& conn.COLD_DEFERRED.val = 0 := mark.trans ready.clear
  refine ⟨⟨ready.config, ready.bounded, ready.minimum, ready.cap, ready.floor, ready.ordered,
    ready.covered.released reached deadline _ mark, clear⟩, ⟨clear, ?_, .inr ⟨rfl, ready.floor, ready.sent⟩⟩, rfl⟩
  by_cases again : timerReached deadline now = 0
  · exact rowBurstLe_of_ticking_lt le_rfl (tickingCount_lt ready.clear clear rfl rfl rfl le_rfl le_rfl
      (probeWork_le id id rfl .rfl (.inr rfl) le_rfl fun _ => le_max_right _ _) (.inl ⟨again, one⟩))
  · have same : timerReached deadline now = 1 := Nat.le_antisymm (timerReached_le _ _) (Nat.pos_of_ne_zero again)
    refine rowBurstLe_of_ticking_le now _ _ rfl ?_ rfl le_rfl
    obtain ⟨rest, before, counted⟩ := tickingCount_parts now (row := row)
      (row' := { TcpEffect.tickEcnReleased row deadline reduced with incarnation.cold_mask := mask })
      ready.clear clear rfl rfl rfl
    rw [before, counted]
    change _ + timerReached deadline now + _ + _ + liveCount (timerReached deadline now) 1 _ ≤ _
    rw [same, one]
    exact le_rfl

/-- **The retransmission stage of `tick` does not raise the burst.** -/
theorem tick_retransmit_burst (ready : RetryReady now row)
    (run : TcpEffect.TickRetransRun iR iM eR eM row now after) : RetryDone now row after := by
  cases run with
  | not_due => exact ⟨ready.clear, rowBurstLe_refl now row, .inr ⟨rfl, ready.floor, ready.sent⟩⟩
  | timeout due _ timeout => exact timeout_burst ready due timeout
  | ecn_hold_none due _ _ _ refresh => exact (released_burst ready due refresh).2.1
  | ecn_hold_deferred_wait due _ _ _ _ refresh => exact (released_burst ready due refresh).2.1
  | ecn_hold_deferred_due due _ _ _ again _ refresh timeout =>
    obtain ⟨ready', released, timer⟩ := released_burst ready due refresh
    have done := timeout_burst ready' (timer ▸ again) timeout
    have state := congrArg (·.incarnation.state) (refresh_cold_mask_spec iR iM eR eM _ _ refresh).1
    exact ⟨done.clear, rowBurstLe_trans released.burst done.burst, done.waits.imp id (.imp (·.trans state) id)⟩

end TcpLayerTopTimersBurstRows
