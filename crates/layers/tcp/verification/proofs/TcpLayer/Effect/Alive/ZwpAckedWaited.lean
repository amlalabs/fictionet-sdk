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

/-- `start_wait` leaves a settled wake time settled. -/
private theorem waitTimers_settled {row : conn.Conn B E}
    (settled : row.incarnation.timers.wake = wakeOf row.incarnation.timers) :
    (waitTimers row).wake = wakeOf (waitTimers row) := by
  rcases waitTimers_cases row with same | ⟨-, -, -, moved⟩
  · rw [same]; exact settled
  · rw [moved]; rfl

theorem zwp_acked_waited {una ack : U64} {self taken : conn.Conn B E}
    (settled : alive.Conn.zwp_acked iR iM eR eM taken = ok taken) :
    alive.Conn.zwp_acked iR iM eR eM (waitedRow (closedSince una ack self taken)) =
      ok (waitedRow (closedSince una ack self taken)) := by
  rw [zwp_acked_effect] at settled ⊢
  cases settled with
  | beforeSyn unacked refresh => exact .beforeSyn unacked (refresh_cold_mask_clocks _ _ refresh :)
  | afterSyn acked refresh =>
    obtain ⟨_, masked⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM (zwpAckedAfterSyn taken)
    have same := Library.ok_inj (masked.symm.trans refresh)
    have since : (if taken.incarnation.send.max != taken.incarnation.send.una then taken.now
        else (closedSince una ack self taken).incarnation.retrans.una_since) =
        (closedSince una ack self taken).incarnation.retrans.una_since := by
      by_cases sent : taken.incarnation.send.max = taken.incarnation.send.una
      · simp only [sent, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      · have now := congrArg (·.incarnation.retrans.una_since) same
        simpa only [zwpAckedAfterSyn, closedSince, WindowClosed, sent, bne_iff_ne, ne_eq, not_false_eq_true, and_false,
          ↓reduceIte] using now
    have timers : (zwpAckedAfterSyn (waitedRow (closedSince una ack self taken))).incarnation.timers =
        waitTimers (closedSince una ack self taken) := by
      by_cases opened : taken.incarnation.send.window > 0#u64
      · have unprobed := congrArg (·.incarnation.retrans.probe_ms) same
        have unowed := congrArg (·.incarnation.retrans.probe_owed) same
        have wake := congrArg (·.incarnation.timers) same
        simp only [zwpAckedAfterSyn, opened, ↓reduceIte] at unprobed unowed wake
        have settled : (closedSince una ack self taken).incarnation.timers.wake =
            wakeOf (closedSince una ack self taken).incarnation.timers := by
          rw [closedSince_open fun zero => Nat.lt_irrefl _ (zero ▸ opened), ← wake]
          rfl
        have persist : persistOpened (waitedRow (closedSince una ack self taken)) =
            (waitTimers (closedSince una ack self taken)).persist := by
          change (match taken.incarnation.retrans.probe_owed with
            | .Owed | .Next => taken.now
            | .No => if taken.incarnation.retrans.probe_ms != 0#u64 then seq.FAR
              else (waitTimers (closedSince una ack self taken)).persist) = _
          rw [← unowed, ← unprobed]
          rfl
        refine (ite_eq_left opened).trans ?_
        rw [persist]
        exact congrArg (fun time => { waitTimers (closedSince una ack self taken) with wake := time })
          (waitTimers_settled settled).symm
      · exact ite_eq_right opened
    have shape : zwpAckedAfterSyn (waitedRow (closedSince una ack self taken)) =
        { zwpAckedAfterSyn taken with
          incarnation.timers := waitTimers (closedSince una ack self taken),
          incarnation.retrans.una_since := (closedSince una ack self taken).incarnation.retrans.una_since } := by
      conv_rhs => rw [← since, ← timers]
      rfl
    exact .afterSyn acked (by rw [shape]; exact refresh_cold_mask_clocks (d := taken) _ _ refresh)

end TcpEffect
