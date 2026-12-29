import Library
import TcpLayer.Effect.Output.AwaitsResent
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanNoResend
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Lemmas.Flight.Query
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanNewTxFacts

/-! # Nothing past a gap goes while the timer's segment waits for its ACK (RFC 5681 section 3.1) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurstSent (plan_ack_quiet)

set_option autoImplicit false

namespace TcpLayerTopTimersPlan

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- A row that waits for the timer's segment plans sequence space at SND.NXT only for a resend it owes. -/
theorem plan_awaiting_resends {row : conn.Conn B E} {plan : output.Plan}
    (waits : TcpEffect.awaitsResent row = true)
    (cold : (row.incarnation.cold_mask &&& TcpEffect.planNewColdMask) ≠ 0#u8)
    (issUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (emptied : row.incarnation.send.fin = .Queued → row.send_buffer.len = 0#usize →
      row.incarnation.send.max.val ≤ row.incarnation.send.una.val + 1)
    (run : output.Conn.plan iR iM eR eM row = ok (.Segment plan)) (atNext : plan.seq = row.incarnation.send.next)
    (occupies : 0 < plan.text.val ∨ (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) :
    row.incarnation.resend ≠ .No := by
  intro none_
  obtain ⟨-, below, past⟩ := TcpEffect.awaitsResent_iff.mp waits
  have quiet {p : output.Plan} (ack : output.Conn.plan_ack iR iM eR eM row = ok (some p))
      (used : 0 < p.text.val ∨ (p.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) : False := by
    obtain ⟨text, flags⟩ := plan_ack_quiet iR iM eR eM row p ack
    rw [text, flags] at used
    exact used.elim (Nat.lt_irrefl 0) (· rfl)
  have syn {flags : U8} (planned : output.Conn.plan_syn iR iM eR eM row flags = ok (some plan)) : False := by
    cases (TcpEffect.plan_syn_effect iR iM eR eM row flags _).mp planned with
    | syn atIss =>
      rw [atIss] at past
      omega
    | ack _ ack => exact quiet ack occupies
  cases (TcpEffect.plan_effect iR iM eR eM row _).mp run with
  | ack _ ack seg =>
    cases TcpEffect.segment_or_nothing_segment.mp seg
    exact quiet ack occupies
  | syn _ planned seg =>
    cases TcpEffect.segment_or_nothing_segment.mp seg
    exact syn planned
  | synReceived _ run =>
    cases (TcpEffect.plan_syn_received_effect iR iM eR eM row _).mp run with
    | syn _ planned seg =>
      cases TcpEffect.segment_or_nothing_segment.mp seg
      exact syn planned
    | fin _ queued empty =>
      have := emptied queued empty
      omega
    | ack _ _ ack seg =>
      cases TcpEffect.segment_or_nothing_segment.mp seg
      exact quiet ack occupies
  | opened _ run =>
    cases (TcpEffect.plan_open_effect iR iM eR eM row _).mp run with
    | syn _ planned seg =>
      cases TcpEffect.segment_or_nothing_segment.mp seg
      exact syn planned
    | owed _ resend => exact resend none_
    | pathRetry _ _ _ retry =>
      have := congrArg UScalar.val atNext
      have := (TcpLayerFlight.plan_path_retry_span retry).2.1
      omega
    | pathRetryAck _ _ _ _ _ ack => exact quiet ack occupies
    | fresh _ _ _ run =>
      match (TcpEffect.plan_no_resend_effect iR iM eR eM row _).mp run with
      | .ack_only (ack_ok := ack) (seg_ok := seg) .. =>
        cases TcpEffect.segment_or_nothing_segment.mp seg
        exact quiet ack occupies
      | .cold (cold_ok := run) .. =>
        match (TcpEffect.plan_new_cold_effect iR iM eR eM row _ _).mp run with
        | .awaits_ack (ack_ok := ack) .. => exact quiet ack occupies
        | .limited_transmit (goes := goes) .. | .initial (goes := goes) .. | .tx (goes := goes) .. =>
          exact nomatch goes.symm.trans waits
      | .warm_zero (not_cold := warm) .. | .warm_pos (not_cold := warm) .. => exact cold warm

end TcpLayerTopTimersPlan
