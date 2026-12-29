import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Output.PlanAsk
import TcpLayer.Effect.Output.PlanEcnHold
import TcpLayer.Lemmas.Timers.Plan.HeldFits

/-! # A planner that holds what waits behind a closed window has no probe to send yet

With `COLD_TX` set and nothing in flight, `Held` is the answer of a slow planner that found nothing to ask the peer
and no acknowledgment owed (`held_not_due`). So a probe that is due goes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersPlan

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row : conn.Conn B E}

private theorem not_due (no_ask : output.Conn.plan_ask iR iM eR eM row = ok none)
    (no_ack : output.Conn.plan_ack iR iM eR eM row = ok none) (probing : TcpEffect.probing row = true)
    (sync : ¬ TcpEffect.BeforeSync row.incarnation.state) :
    row.incarnation.retrans.probe_owed = .No ∧
      ¬ ((TcpEffect.probeAt row).val ≤ row.now.val ∧ (TcpEffect.probeAt row).val < seq.FAR.val) := by
  have unowed : row.incarnation.ack_owed = false := by
    cases (TcpEffect.plan_ack_effect iR iM eR eM row _).mp no_ack with
    | quiet quiet => exact Bool.eq_false_iff.mpr (sync ∘ quiet)
  have none_ : TcpEffect.askDue row = false := Bool.eq_false_iff.mpr fun due => by
    rw [TcpEffect.plan_ask_eq, ite_eq_left due] at no_ask
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv no_ask
    cases Library.ok_inj run
  unfold TcpEffect.askDue at none_
  cases owed : row.incarnation.retrans.probe_owed <;> simp_all

private theorem new_tx_not_due {unsent : U64} {counted : Bool}
    (run : output.Conn.plan_new_tx iR iM eR eM row unsent counted = ok .Held) :
    output.Conn.plan_ask iR iM eR eM row = ok none ∧ output.Conn.plan_ack iR iM eR eM row = ok none := by
  have hold : ∀ out, TcpEffect.PlanEcnHoldRun iR iM eR eM row unsent out → out = .Held →
      output.Conn.plan_ask iR iM eR eM row = ok none ∧ output.Conn.plan_ack iR iM eR eM row = ok none := by
    intro out run same
    match run with
    | .data .. => cases same
    | .zero_text (tail_run := tail) .. | .no_room (tail_run := tail) .. =>
      cases tail with
      | no_ack _ _ no_ask no_ack => exact ⟨no_ask, no_ack⟩
      | _ => cases same
  have go : ∀ out, TcpEffect.PlanNewTxRun iR iM eR eM row unsent counted out → out = .Held →
      output.Conn.plan_ask iR iM eR eM row = ok none ∧ output.Conn.plan_ack iR iM eR eM row = ok none := by
    intro out run same
    match run with
    | .ecn_hold _ held => exact hold _ ((TcpEffect.plan_ecn_hold_effect iR iM eR eM row unsent _).mp held) same
    | .send .. => cases same
    | .zero_text (tail_run := tail) .. | .held_by_ep (tail_run := tail) .. =>
      cases tail with
      | no_ack _ _ no_ask no_ack => exact ⟨no_ask, no_ack⟩
      | _ => cases same
  exact go _ ((TcpEffect.plan_new_tx_effect iR iM eR eM row unsent counted _).mp run) rfl

private theorem new_not_due (idle : row.incarnation.send.una = row.incarnation.send.max)
    (cold : (row.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8)
    (run : output.Conn.plan_no_resend iR iM eR eM row = ok .Held) :
    output.Conn.plan_ask iR iM eR eM row = ok none ∧ output.Conn.plan_ack iR iM eR eM row = ok none := by
  match (TcpEffect.plan_no_resend_effect iR iM eR eM row _).mp run with
  | .ack_only (seg_ok := seg) .. => exact absurd seg TcpEffect.segment_or_nothing_not_held
  | .warm_zero (not_cold := hot) .. | .warm_pos (not_cold := hot) .. => exact absurd (cold_tx_clear hot) cold
  | .cold (cold_ok := slow) .. =>
    match (TcpEffect.plan_new_cold_effect iR iM eR eM row _ _).mp slow with
    | .awaits (awaits := waits) .. =>
      have := TcpEffect.awaitsResent_iff.mp waits
      rw [idle] at this
      omega
    | .tx (tx_ok := tx) .. => exact new_tx_not_due tx
    | .initial (initial_ok := initial) .. =>
      match (TcpEffect.plan_new_initial_effect iR iM eR eM row _ _).mp initial with
      | .cold_tx (tx_ok := tx) .. => exact new_tx_not_due tx
      | .hot_pos (clear := hot) .. | .hot_zero (clear := hot) .. => exact absurd hot cold

/-- **While the row probes a closed window, a planner that holds what waits owes no probe, and the time of the next one
has not come.** -/
theorem held_not_due (probing : TcpEffect.probing row = true) (sync : ¬ TcpEffect.BeforeSync row.incarnation.state)
    (cold : (row.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8) (law : PoolProofs.Lawful eR eM)
    (sack : TcpLayerSackInv.SackBoardInv law row) (mss : row.incarnation.congestion.mss.val ≤ 65535)
    (retryEnd : row.flight.retry_end.val ≤ row.incarnation.send.max.val)
    (run : output.Conn.plan iR iM eR eM row = ok .Held) :
    row.incarnation.retrans.probe_owed = .No ∧
      ¬ ((TcpEffect.probeAt row).val ≤ row.now.val ∧ (TcpEffect.probeAt row).val < seq.FAR.val) :=
  have idle := (TcpEffect.probing_iff.mp probing).2.1.symm
  have none_ := passed_of_new idle (new_not_due idle cold) law sack mss retryEnd .held run
  not_due none_.1 none_.2 probing sync

end TcpLayerTopTimersPlan
