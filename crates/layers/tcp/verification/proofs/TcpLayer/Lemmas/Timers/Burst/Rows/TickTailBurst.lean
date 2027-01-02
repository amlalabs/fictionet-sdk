import TcpLayer.Effect.Output.Tick
import TcpLayer.Lemmas.Timers.Burst.Rows.RowStops

/-! # The tail of `tick` does not raise a row's burst measure

`tick_tail_burst`: the delayed-ACK, persist and settle tail of `tick`. An ACK or a probe that becomes owed has used
up the timer that made it due. -/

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
  {now : U64} {row out : conn.Conn B E}

private theorem reached_one {t : U64} (due : seq.reached t now = ok true) : timerReached t now = 1 :=
  ite_eq_left ((TcpLayerTier1.reached_iff _ now true due).mp rfl).symm

/-- The delayed ACK that becomes due is owed. -/
private theorem tickAcked_burst (clear : row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val = 0) {ackDue : Bool}
    (due : seq.reached row.incarnation.timers.ack now = ok ackDue) :
    rowBurstLe now row (TcpEffect.tickAcked row ackDue) := by
  cases ackDue with
  | false => exact rowBurstLe_refl now row
  | true =>
    have stopped : timerReached (TcpEffect.tickAcked row true).incarnation.timers.ack now = 0 := timerReached_far now
    exact rowBurstLe_of_ticking_lt le_rfl (tickingCount_lt clear clear rfl rfl rfl le_rfl
      (stopped.trans_le (Nat.zero_le _))
      (probeWork_le id id rfl .rfl (.inl rfl) le_rfl fun _ => le_max_right _ _)
      (.inr ⟨rfl, rfl, .inr (.inl (by rw [stopped, reached_one due]; exact Nat.one_pos))⟩))

/-- A probe that becomes owed has used up its timer. -/
private theorem probeOwed_burst (clear : row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val = 0)
    (four : HasFourTuple row.incarnation.state) (rto : 0 < row.incarnation.rtt.rto.val)
    (due : seq.reached row.incarnation.timers.persist now = ok true) (probes : TcpEffect.probing row = true) :
    ((TcpEffect.timedOut row).incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      rowBurstLe now row (TcpEffect.settledRow (TcpEffect.probeOwed (TcpEffect.timedOut row) now)) := by
  have clear' := (TcpEffect.timedOut_bit row conn.COLD_DEFERRED (by rw [conn.COLD_RX_eq, conn.COLD_DEFERRED_eq]; decide)).trans clear
  refine ⟨clear', ?_⟩
  have later : timerReached (TcpEffect.probeAgainAt (TcpEffect.timedOut row) now) now = 0 :=
    timerReached_of_not _ _ fun reached => TcpEffect.probeAgainAt_later _ now rto reached.symm
  have used : probeWork now (TcpEffect.settledRow (TcpEffect.probeOwed (TcpEffect.timedOut row) now)) = 0 := by
    unfold probeWork
    split_ifs
    · cases owed : row.incarnation.retrans.probe_owed <;>
        rw [show (TcpEffect.settledRow (TcpEffect.probeOwed (TcpEffect.timedOut row) now)).incarnation.retrans.probe_owed
          = _ from congrArg TcpEffect.probeAsked owed] <;>
        exact (Nat.zero_add _).trans (ite_eq_left rfl)
    · exact congrArg₂ (· + ·) later (ite_eq_left rfl)
    · rfl
  by_cases work : probeWork now row = 0
  · have was := work
    unfold probeWork probeReached at was
    rw [ite_eq_left ⟨four, probes⟩, reached_one due] at was
    obtain ⟨due_, idle⟩ := Nat.add_eq_zero_iff.mp was
    split at due_
    · cases owed : row.incarnation.retrans.probe_owed with
      | No => rw [owed] at due_; dsimp only at due_; omega
      | Owed | Next =>
        have idle : row.incarnation.timers.ack = seq.FAR := by
          unfold ackRuns at idle
          by_contra runs
          exact one_ne_zero ((ite_eq_right runs).symm.trans idle)
        refine rowBurstLe_of_ticking_le now _ _ rfl ?_ rfl ?_
        · obtain ⟨rest, before, counted⟩ := tickingCount_parts now (row := row)
            (row' := TcpEffect.settledRow (TcpEffect.probeOwed (TcpEffect.timedOut row) now))
            clear clear' rfl rfl rfl
          rw [before, counted, work, used]
          exact Nat.add_le_add_right (Nat.add_le_add_left ((timerReached_far now).trans_le (Nat.zero_le _)) _) _
        · unfold rowSendProgress
          rw [show (TcpEffect.settledRow (TcpEffect.probeOwed (TcpEffect.timedOut row) now)).incarnation.retrans.probe_owed
            = _ from congrArg TcpEffect.probeAsked owed, owed,
              show (TcpEffect.settledRow (TcpEffect.probeOwed (TcpEffect.timedOut row)
            now)).incarnation.ack_owed = row.incarnation.ack_owed by
              change (row.incarnation.timers.ack != seq.FAR || row.incarnation.ack_owed) = _
              rw [idle, bne_self_eq_false, Bool.false_or]]
          exact le_rfl
    · exact absurd due_ one_ne_zero
  · exact rowBurstLe_of_ticking_lt le_rfl (tickingCount_lt clear clear' rfl rfl rfl le_rfl
      ((timerReached_far now).trans_le (Nat.zero_le _)) (used.trans_le (Nat.zero_le _))
      (.inr ⟨rfl, rfl, .inr (.inr (used.trans_lt (Nat.pos_of_ne_zero work)))⟩))

/-- The probes' timeout does not raise the burst. -/
private theorem probing_tail_burst (clear : row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val = 0)
    (four : HasFourTuple row.incarnation.state) (rto : 0 < row.incarnation.rtt.rto.val)
    (sent : row.incarnation.send.max = row.incarnation.send.una →
      row.incarnation.send.next.val ≤ row.incarnation.send.una.val)
    (due : seq.reached row.incarnation.timers.persist now = ok true) (probes : TcpEffect.probing row = true)
    (tail : TcpEffect.ProbingTail iR iM eR eM row now out) :
    out.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val = 0 ∧ rowBurstLe now row out := by
  cases tail with
  | early => exact ⟨clear, rowBurstLe_of_persist row.owes fun _ => le_max_left _ _⟩
  | ended _ timeout =>
    rcases TcpEffect.probe_timeout_cases probes timeout with ⟨-, -, counted⟩ | ⟨goesOn, -⟩
    · have stopped : Stopped (TcpLayerRetransmitTimeout.advised row) out := by
        cases counted with
        | listen _ _ syn _ listen => exact .of_listen syn listen
        | close _ _ _ _ _ _ _ close =>
          have closed := Stopped.of_close close
          exact ⟨closed.answers, closed.timers, closed.clear, closed.state⟩
      exact ⟨stopped.clear, Stopped.burst (row := row)
        ⟨stopped.answers, stopped.timers, stopped.clear, stopped.state⟩ clear
          (.inr ⟨fun closed => by rw [closed] at four; exact four, sent (TcpEffect.probing_iff.mp probes).2.1⟩)⟩
    · cases goesOn
  | owed _ timeout =>
    rcases TcpEffect.probe_timeout_cases probes timeout with ⟨ended, -⟩ | ⟨-, -, rfl⟩
    · cases ended
    · exact probeOwed_burst clear four rto due probes

/-- **The tail of `tick` does not raise the burst**, and sets no deferral mark. -/
theorem tick_tail_burst (clear : row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val = 0)
    (waits : row.incarnation.timers.persist = seq.FAR ∨
      HasFourTuple row.incarnation.state ∧ 0 < row.incarnation.rtt.rto.val ∧
        (row.incarnation.send.max = row.incarnation.send.una →
          row.incarnation.send.next.val ≤ row.incarnation.send.una.val))
    (run : TcpEffect.TickTailRun iR iM eR eM row now out) :
    out.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val = 0 ∧ rowBurstLe now row out := by
  cases run with
  | not_due ackDue _ settled =>
    rw [TcpEffect.settle_eq] at settled
    obtain rfl := ok_inj settled
    exact ⟨clear, rowBurstLe_trans (tickAcked_burst clear ackDue)
      (rowBurstLe_of_persist row.owes fun _ => le_max_right _ _)⟩
  | persist_due ackDue _ quiet _ settled =>
    rw [TcpEffect.settle_eq] at settled
    obtain rfl := ok_inj settled
    exact ⟨clear, rowBurstLe_trans (tickAcked_burst clear ackDue)
      (rowBurstLe_of_persist row.owes fun probes => absurd (quiet.symm.trans probes) Bool.false_ne_true)⟩
  | probing ackDue due probes tail =>
    rcases waits with far | ⟨four, rto, sent⟩
    · rw [far, TcpLayerTier1.reached_far] at due
      cases ok_inj due
    · exact (probing_tail_burst (row := TcpEffect.tickAcked row _) clear four rto sent due probes tail).imp id
        (rowBurstLe_trans (tickAcked_burst clear ackDue))

end TcpLayerTopTimersBurstRows
