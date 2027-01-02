import TcpLayer.Lemmas.NoHangs.AskBit
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.PersistDue

/-! # What a send leaves to ask the peer

A segment that takes sequence space leaves nothing to ask. Another one asks nothing new, and the ask itself goes:
the probe of a closed window, or the keep-alive. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurst TcpLayerTopTimersBurstSent

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {B E : Type} {before row after : conn.Conn B E} {plan : output.Plan} {endSeq now : U64}

/-- After the probe has gone nothing is asked. -/
private theorem askBit_of_went (probing : TcpEffect.probing row = true)
    (probed : (TcpEffect.sentProbeRow row now).incarnation.retrans.probe_ms ≠ 0#u64)
    (later : timerReached (TcpEffect.sentProbeRow row now).incarnation.timers.persist now = 0) :
    askBit now.val (TcpEffect.sentProbeRow row now) = 0 := by
  have still : TcpEffect.probing (TcpEffect.sentProbeRow row now) = true := probing
  unfold askBit
  rw [ite_eq_left still, TcpEffect.probeAt_of_probed probed]
  exact later

theorem sent_ask_le (probes : ProbesAfter now row plan after) (steps : SentStepClocks now before row plan endSeq)
    (seqLe : plan.seq.val ≤ before.incarnation.send.max.val) (endGe : plan.seq.val ≤ endSeq.val)
    (starts : endSeq ≠ plan.seq → before.incarnation.send.una.val ≤ plan.seq.val)
    (keepAlive : row.incarnation.keep_alive_owed = before.incarnation.keep_alive_owed ∨
      row.incarnation.keep_alive_owed = .No) :
    askBit now.val after ≤ askBit now.val before := by
  have una := congrArg UScalar.val steps.una
  have highest := steps.highest
  by_cases empty : endSeq = plan.seq
  swap
  · have flight : row.incarnation.send.max ≠ row.incarnation.send.una := fun flat => by
      have := starts empty
      have := congrArg UScalar.val flat
      exact empty (UScalar.eq_of_val_eq (by omega))
    refine le_of_eq_of_le (askBit_of_flight ?_) (Nat.zero_le _)
    cases probes <;> exact flight
  have max : row.incarnation.send.max = before.incarnation.send.max :=
    UScalar.eq_of_val_eq (highest.trans (max_eq_right (empty ▸ seqLe)))
  have quietLe (sent : conn.Conn B E) (send : sent.incarnation.send = row.incarnation.send)
      (owed : sent.incarnation.keep_alive_owed = row.incarnation.keep_alive_owed)
      (off : TcpEffect.probing sent = false) (offBefore : TcpEffect.probing before = false) :
      askBit now.val sent ≤ askBit now.val before := by
    rw [askBit_of_not_probing off, askBit_of_not_probing offBefore, send, max, steps.una, owed]
    rcases keepAlive with same | none
    · rw [same]
    · rw [none, ite_self]; exact Nat.zero_le _
  cases probes with
  | ended quiet => exact quietLe _ rfl rfl quiet ((steps.probing empty).symm.trans quiet)
  | went probing probed later => exact (askBit_of_went probing probed later).trans_le (Nat.zero_le _)
  | timed time later _ =>
    cases on : TcpEffect.probing row with
    | false => exact quietLe _ rfl rfl on ((steps.probing empty).symm.trans on)
    | true =>
      have still : TcpEffect.probing (TcpEffect.withPersist (TcpEffect.probeNext row) time) = true := on
      have was := (steps.probing empty).symm.trans on
      unfold askBit
      rw [ite_eq_left still, ite_eq_left was, ← steps.owed]
      change (match (match row.incarnation.retrans.probe_owed with | .Owed => conn.Probe.Next | owed => owed) with
        | .Owed | .Next => 1 | .No => _) ≤ _
      cases row.incarnation.retrans.probe_owed with
      | Owed | Next => exact le_rfl
      | No =>
        by_cases unprobed : before.incarnation.retrans.probe_ms = 0#u64
        · rw [TcpEffect.probeAt_of_unprobed unprobed,
            TcpEffect.probeAt_of_unprobed (row := TcpEffect.withPersist (TcpEffect.probeNext row) time) (steps.wait.trans unprobed)]
          refine le_of_eq (congrArg (reachedAt · now.val) ?_)
          change core.num.U64.saturating_add row.incarnation.retrans.una_since (TcpEffect.rtoMs row) = _
          rw [steps.first empty]
          unfold TcpEffect.rtoMs
          rw [steps.rtt]
        · rw [TcpEffect.probeAt_of_probed unprobed,
            TcpEffect.probeAt_of_probed (row := TcpEffect.withPersist (TcpEffect.probeNext row) time) (steps.wait ▸ unprobed),
              ← steps.persist]
          exact later

/-- The segment that asks leaves nothing to ask. -/
theorem sent_ask_clear (probes : ProbesAfter now row plan after)
    (below : plan.seq < row.incarnation.send.una)
    (keepAlive : TcpEffect.probing row = false → row.incarnation.keep_alive_owed = .No) :
    askBit now.val after = 0 := by
  have quiet (sent : conn.Conn B E) (owed : sent.incarnation.keep_alive_owed = row.incarnation.keep_alive_owed)
      (same : TcpEffect.probing sent = TcpEffect.probing row) (off : TcpEffect.probing row = false) :
      askBit now.val sent = 0 := by
    rw [askBit_of_not_probing (same.trans off), owed, keepAlive off, ite_self]
  cases probes with
  | ended off => exact quiet _ rfl rfl off
  | went probing probed later => exact askBit_of_went probing probed later
  | timed time _ other => exact quiet _ rfl rfl (Bool.eq_false_iff.mpr fun on => other on below)

end TcpLayerNoHangs
