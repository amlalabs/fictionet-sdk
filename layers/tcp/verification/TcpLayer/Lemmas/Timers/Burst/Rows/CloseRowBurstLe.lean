import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Burst.Rows.CloseRowTicking
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc.Spec

/-! # `close_row` does not raise a row's burst measure -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock

open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersBurstRows

/-- `close_row` never raises a row's burst: the closed row ticks nothing, keeps its reset,
and owes neither a SYN, a keep-alive nor an ACK. -/
theorem close_row_burst_le {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (clk : U64) (row row' : conn.Conn B E)
    (h : arrive.Conn.close_row iR iM eR eM row = ok row') :
    rowBurstLe clk row row' := by
  obtain ⟨hpa, htc, hrb, _, hst, _⟩ := close_row_ticking_zero iR iM eR eM clk row row' h
  have hsp : rowSendProgress row' ≤ rowSendProgress row := by
    obtain ⟨rs, row1, _, hcl, hrow1, _⟩ := TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM row
    rw [hcl] at h; obtain rfl := ok_inj h
    have h1 : synUnsentBit row1 = 0 := by unfold synUnsentBit; rw [hst]; cases row1.incarnation.isn <;> rfl
    have h2 : row1.incarnation.send.next = row.incarnation.send.next := by rw [hrow1]
    have h3 : resendRank row1 = resendRank row := by unfold resendRank; rw [hrow1]
    have h4 : row1.incarnation.keep_alive_owed = conn.KeepAlive.No := by rw [hrow1]
    have h5 : row1.incarnation.ack_owed = false := by rw [hrow1]
    have hgen : ∀ a b c d e f : Nat, 0 * a + b + c + 0 + 0 ≤ d + b + c + e + f := by intros; omega
    unfold rowSendProgress
    rw [h1, h2, h3, h4, h5]
    exact hgen _ _ _ _ _ _
  unfold rowBurstLe
  rcases Nat.lt_or_eq_of_le hpa with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    rw [htc]
    rcases Nat.eq_zero_or_pos (tickingCount clk row) with h0 | hpos
    · exact Or.inr ⟨h0.symm, Or.inr ⟨hrb, hsp⟩⟩
    · exact Or.inl hpos

end TcpLayerTopTimersBurstRows
