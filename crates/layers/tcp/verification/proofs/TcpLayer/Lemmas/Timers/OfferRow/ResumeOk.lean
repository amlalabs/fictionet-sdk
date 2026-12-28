import TcpLayer.Effect.Output.ResumeWait
import TcpLayer.Lemmas.Timers.Plan.PlanFirstTotal
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal

/-! # `resume_wait` answers on a row whose sums fit (`resume_wait_ok`)

It adds to SND.UNA only for a segment the layer below put off. Then the send buffer must be in range, and the send
edge, unless nothing is left to send. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersOfferRow

theorem resume_wait_ok {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row : conn.Conn B E} (room : 2 * row.send_buffer.len.val ≤ U64.max)
    (edge : row.incarnation.retrans.first_handoff = .Deferred →
      (row.incarnation.send.next = row.incarnation.send.una ∧ row.send_buffer.len = 0#usize) ∨
        row.incarnation.send.una.val +
          max row.incarnation.send.window.val row.incarnation.send.taken.val ≤ U64.max) :
    ∃ out, output.Conn.resume_wait iR iM eR eM row = ok out := by
  refine TcpEffect.resume_wait_answers fun put_off => ?_
  have unsent : (TcpEffect.unsentOf row).val = _ := TcpEffect.unsent_val row
  obtain ⟨mss, mss_ok, -⟩ := TcpLayerTopTimersPlan.data_mss_total iR iM eR eM row
  suffices ∃ count, output.Conn.sendable_unsent iR iM eR eM row (TcpEffect.unsentOf row) mss = ok count from
    this.elim fun count count_ok => ⟨mss, count, mss_ok, count_ok⟩
  rcases edge put_off with ⟨flat, empty⟩ | fits
  · have none_ : TcpEffect.unsentOf row = 0#u64 := UScalar.eq_of_val_eq (by rw [unsent, empty]; simp)
    exact TcpLayerTopTimersPlan.sendable_unsent_of_flat iR iM eR eM flat (by rw [none_]; exact Nat.zero_le _)
  · exact TcpLayerTopTimersPlan.sendable_unsent_total iR iM eR eM row _ mss fits (by omega)

end TcpLayerTopTimersOfferRow
