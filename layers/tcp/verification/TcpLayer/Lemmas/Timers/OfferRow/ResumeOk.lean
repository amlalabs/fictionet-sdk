import TcpLayer.Effect.Output.ResumeWait
import TcpLayer.Lemmas.Timers.Plan.PlanFirstTotal
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal

/-! # `resume_wait` answers on a row whose sums fit (`resume_wait_ok`)

It adds to SND.UNA only for text the layer below put off, so the send buffer must be in range, and with text in
it the send edge. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersOfferRow

theorem resume_wait_ok {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row : conn.Conn B E} (room : 2 * row.send_buffer.len.val ≤ U64.max)
    (edge : row.send_buffer.len ≠ 0#usize → row.incarnation.send.una.val +
      max row.incarnation.send.window.val row.incarnation.send.taken.val ≤ U64.max) :
    ∃ out, output.Conn.resume_wait iR iM eR eM row = ok out := by
  refine TcpEffect.resume_wait_answers fun _ put_off => ?_
  have unsent : (TcpEffect.unsentOf row).val = _ := TcpEffect.unsent_val row
  have text : row.send_buffer.len ≠ 0#usize := fun empty => by
    have waits : 0 < (TcpEffect.unsentOf row).val := by
      unfold TcpEffect.textPutOff at put_off
      split at put_off
      · cases put_off
      · exact of_decide_eq_true put_off
    rw [empty] at unsent
    exact absurd waits (by rw [unsent]; simp)
  obtain ⟨mss, mss_ok, -⟩ := TcpLayerTopTimersPlan.data_mss_total iR iM eR eM row
  obtain ⟨count, count_ok⟩ := TcpLayerTopTimersPlan.sendable_unsent_total iR iM eR eM row
    (TcpEffect.unsentOf row) mss (edge text) (by omega)
  exact ⟨mss, count, mss_ok, count_ok⟩

end TcpLayerTopTimersOfferRow
