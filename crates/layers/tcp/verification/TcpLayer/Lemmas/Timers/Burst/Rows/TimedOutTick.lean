import TcpLayer.Effect.Alive.IdleDue
import TcpLayer.Effect.Output.Tick
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Timers.Burst.Rows.CloseRowTicking

/-! # A tick at a reached user timeout closes the row

`tick_timed_out`: `output.Conn.tick` of a row whose user timeout is reached
only moves the row's clock (its wake time is not reached) or closes it. The
other way out of `idle_due`, a zero-window probe the peer answered, needs a
user timeout that runs, and an answered probe stops it
(`unanswered_of_timeout`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersBurstRows

/-- While a zero-window probe is answered the user timeout does not run. -/
theorem unanswered_of_timeout {B E : Type} {row : conn.Conn B E}
    (exact : (row.idle = conn.Idle.Off → row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
      (row.idle = conn.Idle.On →
        row.keep_alive_at.val = keepAliveDeadline row ∧
        row.user_timeout_at.val = userTimeoutDeadline row))
    (runs : row.incarnation.user_timeout_at.val < seq.FAR.val) : ¬ TcpEffect.ProbeAnswered row := by
  rintro ⟨window, answered, synchronized⟩
  have stopped : row.user_timeout_at.val = seq.FAR.val := by
    cases idle : row.idle with
    | Off => rw [(exact.1 idle).2]
    | On =>
      rw [(exact.2 idle).2]
      have window' : row.send.window = 0#u64 := window
      have answered' : row.probe_answered = conn.Answered.Yes := answered
      have acked : (row.send.una == row.send.iss) = false :=
        beq_eq_false_iff_ne.mpr fun same => by
          have := congrArg UScalar.val same
          change row.incarnation.send.una.val = row.incarnation.send.iss.val at this
          omega
      unfold userTimeoutDeadline
      simp only [window', answered', acked, and_self, ↓reduceIte, ite_self]
  exact absurd stopped (Nat.ne_of_lt runs)

/-- A tick of a row whose user timeout is reached closes it, or only moves its
clock. -/
theorem tick_timed_out {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E)
    (reached : row.incarnation.user_timeout_at.val ≤ now.val ∧
      row.incarnation.user_timeout_at.val < seq.FAR.val)
    (unanswered : ¬ TcpEffect.ProbeAnswered row)
    (h : output.Conn.tick iR iM eR eM row now = ok row') :
    row' = TcpEffect.tickClocked row now ∨
      (probeAnsBit row' ≤ probeAnsBit row ∧
        (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
        row'.incarnation.state = conn.State.Closed ∧
        row'.incarnation.timers = conn.Timers.NONE) := by
  have closed : ∀ from_ : conn.Conn B E, arrive.Conn.close_row iR iM eR eM from_ = ok row' →
      probeAnsBit from_ = probeAnsBit row →
      probeAnsBit row' ≤ probeAnsBit row ∧
        (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
        row'.incarnation.state = conn.State.Closed ∧
        row'.incarnation.timers = conn.Timers.NONE := fun from_ close same => by
    obtain ⟨probe, _, _, mask, state, timers⟩ :=
      close_row_ticking_zero iR iM eR eM now from_ row' close
    exact ⟨same ▸ probe, mask, state, timers⟩
  have notUnreached : seq.reached row.incarnation.user_timeout_at now ≠ ok false := fun unreached => by
    have := (TcpLayerTier1.reached_iff _ now false unreached).2 reached
    cases this
  cases (TcpEffect.tick_effect iR iM eR eM row now row').mp h with
  | quiet => exact Or.inl rfl
  | time_wait_close _ _ close => exact Or.inr (closed _ close rfl)
  | fin_wait_2_deleted _ _ _ delete =>
    obtain ⟨_, _, _, _, _, _, close⟩ :=
      (TcpEffect.flush_and_close_effect iR iM eR eM _ row').mp delete
    exact Or.inr (closed _ close rfl)
  | idle_closed _ _ _ idle =>
    cases (TcpEffect.idle_due_effect iR iM eR eM _ now _).mp idle with
    | rearm _ unreached _ _ _ => exact absurd unreached notUnreached
    | answered _ _ _ answered _ => exact absurd answered unanswered
    | close _ _ _ _ _ _ _ _ close => exact Or.inr (closed _ close rfl)
  | timers _ _ _ idle _ _ =>
    cases (TcpEffect.idle_due_effect iR iM eR eM _ now _).mp idle with
    | quiet _ unreached _ _ => exact absurd unreached notUnreached
    | rearm _ unreached _ _ _ => exact absurd unreached notUnreached
    | answered _ _ _ answered _ => exact absurd answered unanswered

end TcpLayerTopTimersBurstRows
