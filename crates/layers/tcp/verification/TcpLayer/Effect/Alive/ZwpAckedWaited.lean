import TcpLayer.Effect.Alive.ZwpAcked
import TcpLayer.Effect.Arrive.TakeWindow
import TcpLayer.Effect.Conn.RefreshColdMaskClocks

/-! # `zwp_acked` after the last steps of `take_window`

A row that `zwp_acked` leaves as it is stays so after `closedSince` and `waitedRow`: the restarted `una_since` is
the time `zwp_acked` would write itself. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem zwp_acked_waited {self taken : conn.Conn B E}
    (settled : alive.Conn.zwp_acked iR iM eR eM taken = ok taken) :
    alive.Conn.zwp_acked iR iM eR eM (waitedRow (closedSince self taken)) =
      ok (waitedRow (closedSince self taken)) := by
  rw [zwp_acked_effect] at settled ⊢
  cases settled with
  | beforeSyn unacked refresh => exact .beforeSyn unacked (refresh_cold_mask_clocks _ _ refresh :)
  | afterSyn acked refresh =>
    have since : (if taken.incarnation.send.max != taken.incarnation.send.una then taken.now
        else (closedSince self taken).incarnation.retrans.una_since) =
        (closedSince self taken).incarnation.retrans.una_since := by
      by_cases sent : taken.incarnation.send.max = taken.incarnation.send.una
      · simp only [sent, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      · obtain ⟨_, masked⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM (zwpAckedAfterSyn taken)
        have now := congrArg (·.incarnation.retrans.una_since) (Library.ok_inj (masked.symm.trans refresh))
        simpa only [zwpAckedAfterSyn, closedSince, sent, bne_iff_ne, ne_eq, not_false_eq_true, and_false,
          ↓reduceIte] using now
    have shape : zwpAckedAfterSyn (waitedRow (closedSince self taken)) =
        { zwpAckedAfterSyn taken with
          incarnation.timers := waitTimers (closedSince self taken),
          incarnation.retrans.una_since := (closedSince self taken).incarnation.retrans.una_since } := by
      conv_rhs => rw [← since]
      rfl
    exact .afterSyn acked (by rw [shape]; exact refresh_cold_mask_clocks (d := taken) _ _ refresh)

end TcpEffect
