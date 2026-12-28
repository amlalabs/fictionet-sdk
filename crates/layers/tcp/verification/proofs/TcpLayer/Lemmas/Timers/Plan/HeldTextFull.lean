import TcpLayer.Lemmas.Timers.Plan.HeldFits

/-! # A planner that passes by text it may send has no timestamp octets left

Text that may go by one of the three rules of RFC 9293 3.8.6.2.1 is text the window lets go (`TextGoes.fits`). So on a
row with nothing in flight, outside fast recovery and an ECN hold, the planner passes it by (`PassedBy`) only when
Timestamps are on and the octets of this millisecond are used up (`passed_text_full`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj sub0_val)

set_option autoImplicit false

namespace TcpLayerTopTimersPlan

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- Nothing is in flight, text waits, and one of the three rules of RFC 9293 3.8.6.2.1 lets it go. -/
structure TextGoes (row : conn.Conn B E) : Prop where
  una : row.incarnation.send.una = row.incarnation.send.max
  next : row.incarnation.send.next = row.incarnation.send.una
  text : 0 < row.send_buffer.len.val
  window : 0 < row.incarnation.send.taken.val
  before : row.incarnation.send.una.val < row.incarnation.send.edge.val
  noHold : row.incarnation.ecn.timer_hold = false
  notFast : row.incarnation.congestion.recovery ≠ .Fast
  mssPos : 0 < row.incarnation.agreed.send_mss.val
  cwnd : row.incarnation.agreed.send_mss.val ≤ row.incarnation.congestion.cwnd.val
  initial : row.incarnation.send.max.val ≤ row.incarnation.send.iss.val + 1 →
    row.incarnation.send_cold.iw_sent = 0#u64
  mayGo : row.incarnation.agreed.send_mss.val ≤ min row.send_buffer.len.val row.incarnation.send.taken.val ∨
    row.send_buffer.len.val ≤ row.incarnation.send.taken.val ∨
    row.incarnation.send.max_window.val ≤ 2 * min row.send_buffer.len.val row.incarnation.send.taken.val

variable {row : conn.Conn B E}

/-- The window rules leave at least one octet to go. -/
theorem TextGoes.sendable (goes : TextGoes row) {unsent mss text : U64}
    (waits : unsent.val = row.send_buffer.len.val) (positive : 0 < mss.val)
    (atMost : mss.val ≤ row.incarnation.agreed.send_mss.val)
    (run : output.Conn.sendable_unsent iR iM eR eM row unsent mss = ok text) : 0 < text.val := by
  have some_ := goes.text
  have window := goes.window
  have cwnd := goes.cwnd
  have next := congrArg UScalar.val goes.next
  have before := goes.before
  have opens : TcpEffect.sendOpen row = row.incarnation.send.taken := by
    unfold TcpEffect.sendOpen
    rw [ite_eq_left (goes.next.trans goes.una)]
  cases (TcpEffect.sendable_unsent_effect iR iM eR eM row unsent mss text).mp run with
  | fast _ c m =>
    have := TcpEffect.min64_val c
    have := TcpEffect.min64_val m
    omega
  | allowed _ w edge usable both _ _ m left_ out =>
    rw [opens] at w
    have := TcpEffect.min64_val w
    have edgeVal := TcpLayerCongestion.add_ok_val edge
    have := sub0_val usable
    have := TcpEffect.min64_val both
    have := TcpEffect.min64_val m
    have := sub0_val left_
    have := TcpEffect.min64_val out
    omega
  | held _ w edge usable both double deny =>
    exfalso
    rw [opens] at w
    have w := TcpEffect.min64_val w
    have edgeVal := TcpLayerCongestion.add_ok_val edge
    have u := sub0_val usable
    have b := TcpEffect.min64_val both
    have d := TcpLayerCongestion.mul_ok_val double
    unfold TcpEffect.sendableAllowGuard at deny
    simp only [goes.next, decide_true, Bool.or_true, Bool.true_or, Bool.true_and, Bool.and_true, Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at deny
    obtain ⟨⟨⟨small, over⟩, less⟩, _⟩ := deny
    have over := Nat.lt_of_not_le over
    have small := Nat.lt_of_not_le small
    have less := Nat.lt_of_not_le less
    have two : (2#u64 : U64).val = 2 := rfl
    rw [two] at d
    rcases goes.mayGo with h | h | h <;> omega

/-- So the window leaves some of the text to go in a segment of any length. -/
theorem TextGoes.fits (goes : TextGoes row) : TextFits iR iM eR eM row := by
  have unsent : (TcpEffect.unsentOf row).val = row.send_buffer.len.val := by
    have left_ : (TcpEffect.unsentOf row).val = _ := TcpEffect.unsent_val row
    have := congrArg UScalar.val goes.next
    omega
  exact { goes with
    text := (show 0 < (TcpEffect.unsentOf row).val from unsent ▸ goes.text)
    fits := fun longest positive atMost run => goes.sendable unsent positive (atMost.trans (by
      obtain ⟨_, answers, le⟩ := data_mss_total (iR := iR) (iM := iM) (eR := eR) (eM := eM) row
      exact ok_inj (answers.symm.trans longest) ▸ le)) run }

/-- **A planner that passes by text which may go has no timestamp octet left in this millisecond.** -/
theorem passed_text_full (goes : TextGoes row) (law : PoolProofs.Lawful eR eM)
    (sack : TcpLayerSackInv.SackBoardInv law row) (mss : row.incarnation.congestion.mss.val ≤ 65535)
    (retryEnd : row.flight.retry_end.val ≤ row.incarnation.send.max.val) {out : output.Planned} (passed : PassedBy row out)
    (run : output.Conn.plan iR iM eR eM row = ok out) : StampSpent row :=
  passed_fits goes.fits law sack mss retryEnd passed run

end TcpLayerTopTimersPlan

