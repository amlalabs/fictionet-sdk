import TcpLayer.Effect.Output.Fits
import TcpLayer.Lemmas.Timers.Plan.HeldFits

/-! # A planner that holds text the override timer lets go has no timestamp octets left

Once the persist timer has run out with nothing in flight and the window open, text goes even when the rules against
the silly window syndrome hold it back (RFC 9293 3.8.6.2.1). Outside fast recovery and an ECN hold the planner then
answers `Held` only when the octets of this millisecond are used up (`held_due`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj sub0_val)

set_option autoImplicit false

namespace TcpLayerTopTimersPlan

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- Nothing is in flight, text waits behind an open window, and the persist timer has run out. -/
structure OverrideDue (row : conn.Conn B E) : Prop where
  una : row.incarnation.send.una = row.incarnation.send.max
  next : row.incarnation.send.next = row.incarnation.send.una
  text : TcpEffect.unsentOf row > 0#u64
  window : row.incarnation.send.window ≠ 0#u64
  cwndPos : 0 < row.incarnation.congestion.cwnd.val
  due : row.incarnation.timers.persist.val ≤ row.now.val
  runs : row.incarnation.timers.persist.val < seq.FAR.val
  noHold : row.incarnation.ecn.timer_hold = false
  notFast : row.incarnation.congestion.recovery ≠ .Fast
  mssPos : 0 < row.incarnation.agreed.send_mss.val

variable {row : conn.Conn B E}

theorem OverrideDue.reached (text : OverrideDue row) {answer : Bool}
    (run : seq.reached row.incarnation.timers.persist row.now = ok answer) : answer = true := by
  rw [TcpLayerTier1.seq_reached_eq] at run
  exact (ok_inj run).symm.trans (decide_eq_true ⟨text.due, text.runs⟩)

/-- The window has room for some of the text. -/
theorem OverrideDue.fits (text : OverrideDue row) {mss count : U64} (positive : 0 < mss.val)
    (run : output.Conn.fits iR iM eR eM row (TcpEffect.unsentOf row) mss = ok count) : 0 < count.val := by
  cases (TcpEffect.fits_effect iR iM eR eM row _ mss count).mp run with
  | mk window edge room least out =>
    have := TcpEffect.min64_val window
    have := TcpLayerCongestion.add_ok_val edge
    have := sub0_val room
    have := TcpEffect.min64_val least
    have := TcpEffect.min64_val out
    have := congrArg UScalar.val text.next
    have := text.cwndPos
    have : row.incarnation.send.window.val ≠ 0 := fun zero => text.window (UScalar.eq_of_val_eq zero)
    have : 0 < (TcpEffect.unsentOf row).val := text.text
    omega

theorem OverrideDue.new_text (text : OverrideDue row) {goes : U64}
    (run : output.Conn.plan_new_text iR iM eR eM row (TcpEffect.unsentOf row) goes = ok .Held) : False := by
  have go : ∀ out, TcpEffect.PlanNewTextRun iR iM eR eM row (TcpEffect.unsentOf row) goes out → out = .Held → False := by
    intro out run same
    match run with
    | .segment .. | .persist .. | .keep_alive .. | .ack .. => cases same
    | .no_ack (persist_ok := persist) (no_persist := stopped) .. =>
      obtain rfl := text.reached persist
      rcases stopped with idle | none_
      · simp [TcpEffect.planNewTextPersistGuard, text.una] at idle
      · exact absurd (text.fits text.mssPos none_) (Nat.lt_irrefl 0)
  exact go _ ((TcpEffect.plan_new_text_effect iR iM eR eM row _ goes _).mp run) rfl

theorem OverrideDue.new_tx (text : OverrideDue row) {counted : Bool}
    (run : output.Conn.plan_new_tx iR iM eR eM row (TcpEffect.unsentOf row) counted = ok .Held) : StampSpent row := by
  have slow : TcpEffect.planNewTxInFast row = false := by
    have := text.notFast
    unfold TcpEffect.planNewTxInFast
    split <;> simp_all
  have tail {mss room : U64} {holds : Bool} (mssRun : output.Conn.next_mss iR iM eR eM row = ok mss)
      (left_ : output.Conn.ts_byte_room iR iM eR eM row = ok room) :
      ∀ out, TcpEffect.PlanNewTxTail iR iM eR eM row (TcpEffect.unsentOf row) mss room holds out → out = .Held →
        StampSpent row := by
    intro out run same
    cases run with
    | persist_text | ask | ack => cases same
    | no_ack persist stopped =>
      obtain rfl := text.reached persist
      cases stopped with
      | not_due idle => simp [TcpEffect.planNewTxPersistGuard, slow, text.una] at idle
      | nothing_fits _ fits least =>
        have := text.fits ((next_mss_bounds mssRun).2 text.mssPos) fits
        have least : (0#u64 : U64).val = _ := TcpEffect.min64_val least
        have zero : (0#u64 : U64).val = 0 := rfl
        obtain rfl : room = 0#u64 := UScalar.eq_of_val_eq (by omega)
        exact (TcpEffect.ts_byte_room_effect iR iM eR eM row _).mp left_
  have go : ∀ out, TcpEffect.PlanNewTxRun iR iM eR eM row (TcpEffect.unsentOf row) counted out → out = .Held →
      StampSpent row := by
    intro out run same
    match run with
    | .ecn_hold hold _ => exact absurd (hold.symm.trans text.noHold) (by decide)
    | .send .. => cases same
    | .held_by_ep (mss_ok := mssRun) (ts_ok := left_) (tail_run := run) ..
    | .zero_text (mss_ok := mssRun) (ts_ok := left_) (tail_run := run) .. => exact tail mssRun left_ _ run same
  exact go _ ((TcpEffect.plan_new_tx_effect iR iM eR eM row _ counted _).mp run) rfl

theorem OverrideDue.new_ (text : OverrideDue row)
    (run : output.Conn.plan_no_resend iR iM eR eM row = ok .Held) : StampSpent row := by
  have same {unsent : U64} (read : conn.Conn.unsent iR iM eR eM row = ok unsent) : TcpEffect.unsentOf row = unsent :=
    ok_inj ((conn.Conn.unsent_eq iR iM eR eM row).symm.trans read)
  match (TcpEffect.plan_no_resend_effect iR iM eR eM row _).mp run with
  | .ack_only (seg_ok := seg) .. => exact absurd seg TcpEffect.segment_or_nothing_not_held
  | .warm_zero (unsent_zero := read) (text_ok := planned) .. | .warm_pos (unsent_ok := read) (text_ok := planned) .. =>
    exact (text.new_text (same read ▸ planned)).elim
  | .cold (unsent_ok := read) (cold_ok := cold) .. =>
    obtain rfl := same read
    match (TcpEffect.plan_new_cold_effect iR iM eR eM row _ _).mp cold with
    | .awaits (awaits := waits) .. =>
      have := TcpEffect.awaitsResent_iff.mp waits
      rw [text.next, text.una] at this
      omega
    | .tx (tx_ok := tx) .. => exact text.new_tx tx
    | .initial (initial_ok := initial) .. =>
      match (TcpEffect.plan_new_initial_effect iR iM eR eM row _ _).mp initial with
      | .cold_tx (tx_ok := tx) .. => exact text.new_tx tx
      | .hot_pos (text_ok := planned) .. | .hot_zero (text_ok := planned) .. => exact (text.new_text planned).elim

/-- **A planner that holds text which a persist timer that ran out lets go has no timestamp octet left in this
millisecond.** -/
theorem held_due (text : OverrideDue row) (law : PoolProofs.Lawful eR eM)
    (sack : TcpLayerSackInv.SackBoardInv law row) (mss : row.incarnation.congestion.mss.val ≤ 65535)
    (retryEnd : row.flight.retry_end.val ≤ row.incarnation.send.max.val)
    (run : output.Conn.plan iR iM eR eM row = ok .Held) : StampSpent row :=
  passed_of_new text.una text.new_ law sack mss retryEnd .held run

end TcpLayerTopTimersPlan
