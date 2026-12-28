import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Effect.Output.PlanLost
import TcpLayer.Effect.Output.PlanNoResend
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanNewText
import TcpLayer.Effect.Output.PlanNewTx
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.SendableCounted
import TcpLayer.Effect.Output.SendableUnsent
import TcpLayer.Effect.Output.StampHeld
import TcpLayer.Effect.Output.TsByteRoom
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Output.DataMssCold
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Flight.Query
import TcpLayer.Lemmas.Sack.Recovery.Helpers
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Timers.Plan.PlanFirstTotal
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Lemmas.Timers.Plan.StampSpent
import TcpLayer.Effect.Output.WaitFrom

/-! # A planner that holds text the window lets go has no timestamp octets left

On a row with nothing in flight whose window leaves some of the text to go, outside fast recovery and an ECN hold,
the planner answers `Held` only when Timestamps are on and the octets of this millisecond are used up (`held_fits`):
a retransmission has no text to carry, and the new text is at least one octet wherever a timestamp octet is left. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj sub0_val)

set_option autoImplicit false

namespace TcpLayerTopTimersPlan

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- Nothing is in flight, and the window lets some of the unsent text go in one segment. -/
structure TextFits (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) : Prop where
  una : row.incarnation.send.una = row.incarnation.send.max
  noHold : row.incarnation.ecn.timer_hold = false
  notFast : row.incarnation.congestion.recovery ≠ .Fast
  mssPos : 0 < row.incarnation.agreed.send_mss.val
  initial : row.incarnation.send.max.val ≤ row.incarnation.send.iss.val + 1 →
    row.incarnation.send_cold.iw_sent = 0#u64
  text : TcpEffect.unsentOf row > 0#u64
  fits : ∀ {bound mss text}, output.Conn.data_mss iR iM eR eM row = ok bound → 0 < mss.val → mss.val ≤ bound.val →
    output.Conn.sendable_unsent iR iM eR eM row (TcpEffect.unsentOf row) mss = ok text → 0 < text.val

variable {row : conn.Conn B E}

/-- The SACK blocks leave at least one octet of a segment for text. -/
theorem data_mss_cold_bounds {mss : U64} (run : output.Conn.data_mss_cold iR iM eR eM row = ok mss) :
    mss.val ≤ row.incarnation.agreed.send_mss.val ∧
      (0 < row.incarnation.agreed.send_mss.val → 0 < mss.val) := by
  cases (TcpEffect.data_mss_cold_effect iR iM eR eM row mss).mp run with
  | no_blocks _ => exact ⟨Nat.le_refl _, id⟩
  | with_blocks some_ extra sub =>
    have := sub0_val sub
    unfold TcpEffect.sackBlocksCapNat at some_ extra
    refine ⟨by omega, fun positive => ?_⟩
    cases stamps : row.incarnation.agreed.stamps <;> simp only [stamps] at some_ extra <;>
      (repeat' split at some_) <;> simp_all <;> omega

/-- The segment the slow path plans is no longer than the one `data_mss` answers. -/
theorem data_mss_cold_le {mss : U64} (run : output.Conn.data_mss_cold iR iM eR eM row = ok mss) :
    ∃ bound, output.Conn.data_mss iR iM eR eM row = ok bound ∧ mss.val ≤ bound.val := by
  by_cases hot : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
  · exact ⟨_, TcpEffect.data_mss_hot iR iM eR eM row hot, (data_mss_cold_bounds run).1⟩
  · exact ⟨mss, (TcpEffect.data_mss_cold_eq iR iM eR eM row hot).trans run, Nat.le_refl _⟩

/-- Text that goes in a segment goes in a shorter one. -/
theorem sendable_shorter {unsent mss shorter text some_ : U64} (positive : 0 < shorter.val) (le : shorter.val ≤ mss.val)
    (run : output.Conn.sendable_unsent iR iM eR eM row unsent mss = ok text) (goes : 0 < text.val)
    (short : output.Conn.sendable_unsent iR iM eR eM row unsent shorter = ok some_) : 0 < some_.val := by
  have run := (TcpEffect.sendable_unsent_effect iR iM eR eM row unsent mss text).mp run
  cases (TcpEffect.sendable_unsent_effect iR iM eR eM row unsent shorter some_).mp short with
  | fast guard cwnd out =>
    cases run with
    | fast _ cwnd' out' =>
      obtain rfl := ok_inj (cwnd.symm.trans cwnd')
      have := TcpEffect.min64_val out
      have := TcpEffect.min64_val out'
      omega
    | allowed slow | held slow => cases guard.symm.trans slow
  | allowed slow window edge usable both _ _ fits left_ out =>
    cases run with
    | fast guard => cases guard.symm.trans slow
    | held => exact absurd goes (Nat.lt_irrefl 0)
    | allowed _ window' edge' usable' both' _ _ fits' left' out' =>
      obtain rfl := ok_inj (window.symm.trans window')
      obtain rfl := ok_inj (edge.symm.trans edge')
      obtain rfl := ok_inj (usable.symm.trans usable')
      obtain rfl := ok_inj (both.symm.trans both')
      obtain rfl := ok_inj (left_.symm.trans left')
      have := TcpEffect.min64_val fits
      have := TcpEffect.min64_val out
      have := TcpEffect.min64_val fits'
      have := TcpEffect.min64_val out'
      omega
  | @held _ _ _ bothLen _ slow window edge usable both double deny =>
    cases run with
    | fast guard => cases guard.symm.trans slow
    | held => exact absurd goes (Nat.lt_irrefl 0)
    | allowed _ window' edge' usable' both' double' allow =>
      exfalso
      obtain rfl := ok_inj (window.symm.trans window')
      obtain rfl := ok_inj (edge.symm.trans edge')
      obtain rfl := ok_inj (usable.symm.trans usable')
      obtain rfl := ok_inj (both.symm.trans both')
      obtain rfl := ok_inj (double.symm.trans double')
      unfold TcpEffect.sendableAllowGuard at allow deny
      simp only [Bool.or_eq_false_iff, Bool.or_eq_true, decide_eq_false_iff_not, decide_eq_true_eq] at allow deny
      obtain ⟨⟨⟨small, over⟩, less⟩, again⟩ := deny
      rcases allow with ((large | over') | less') | again'
      · have ⟨full, room⟩ := Bool.and_eq_true_iff.mp large
        have shorterFits : decide (bothLen ≥ shorter) = true := decide_eq_true (le.trans (of_decide_eq_true full))
        have belowRoom : (decide (shorter.val ≤ row.incarnation.send.edge.val -
            row.incarnation.send.next.val)) = true ∨
            ((match row.settings.nagle with | .On => false | .Off => true) ||
              decide (row.incarnation.send.next = row.incarnation.send.una)) = true := by
          rcases Bool.or_eq_true_iff.mp room with unheld | edge
          · exact .inr unheld
          · exact .inl (decide_eq_true (le.trans (of_decide_eq_true edge)))
        have cap := Bool.or_eq_true_iff.mpr belowRoom.symm
        exact Bool.false_ne_true (small.symm.trans (Bool.and_eq_true_iff.mpr ⟨shorterFits, cap⟩))
      · exact absurd (over'.symm.trans over) (by decide)
      · exact absurd (less'.symm.trans less) (by decide)
      · exact again again'

/-- The same with the cap on the initial window (RFC 5681 3.1), of which nothing is used. -/
theorem TextFits.counted (goes : TextFits iR iM eR eM row) {bound mss text : U64}
    (longest : output.Conn.data_mss iR iM eR eM row = ok bound) (positive : 0 < mss.val) (atMost : mss.val ≤ bound.val)
    (run : output.Conn.sendable_counted iR iM eR eM row (TcpEffect.unsentOf row) mss = ok text) : 0 < text.val := by
  cases (TcpEffect.sendable_counted_effect iR iM eR eM row _ mss text).mp run with
  | uncapped read _ _ _ => exact goes.fits longest positive atMost read
  | @capped _ limit _ _ _ read segments first cap _ _ =>
    exfalso
    unfold TcpEffect.sendableIwCapGuard at cap
    simp only [Bool.and_eq_true, decide_eq_true_eq] at cap
    obtain ⟨⟨atFirst, _⟩, spent⟩ := cap
    have firstVal := TcpLayerCongestion.add_ok_val first
    have one : (1#u64 : U64).val = 1 := rfl
    have atFirst := congrArg UScalar.val atFirst
    have una := congrArg UScalar.val goes.una
    have none_ := congrArg UScalar.val (goes.initial (by omega))
    have zero : (0#u64 : U64).val = 0 := rfl
    have some_ : 0 < limit.val := by
      split at segments
      · rw [← ok_inj segments]; exact Nat.one_pos
      · rw [TcpLayerSegmentOut.initial_window_segments_val _ _ segments]
        unfold TcpProtoSpec.initialWindowSegments
        split_ifs <;> omega
    have spent : limit.val ≤ row.incarnation.send_cold.iw_sent.val := spent
    omega

theorem new_text_not_held {unsent text : U64} (some_ : 0 < text.val)
    (run : output.Conn.plan_new_text iR iM eR eM row unsent text = ok .Held) : False := by
  have go : ∀ out, TcpEffect.PlanNewTextRun iR iM eR eM row unsent text out → out = .Held → False := by
    intro out run same
    match run with
    | .segment .. | .persist .. | .keep_alive .. | .ack .. => cases same
    | .no_ack (no_seg := none_) .. =>
      have none_ := (Bool.or_eq_false_iff.mp none_).1
      exact (of_decide_eq_false none_) some_
  exact go _ ((TcpEffect.plan_new_text_effect iR iM eR eM row unsent text _).mp run) rfl

theorem TextFits.new_tx (goes : TextFits iR iM eR eM row) {counted : Bool}
    (run : output.Conn.plan_new_tx iR iM eR eM row (TcpEffect.unsentOf row) counted = ok .Held) : StampSpent row := by
  have slow : TcpEffect.planNewTxInFast row = false := by
    have := goes.notFast
    unfold TcpEffect.planNewTxInFast
    split <;> simp_all
  have go : ∀ out, TcpEffect.PlanNewTxRun iR iM eR eM row (TcpEffect.unsentOf row) counted out → out = .Held → StampSpent row := by
    intro out run same
    match run with
    | .ecn_hold hold _ => exact absurd (hold.symm.trans goes.noHold) (by decide)
    | .send .. => cases same
    | .held_by_ep (cannot_send := cannot) .. => simp [TcpEffect.planNewTxCanSend, slow] at cannot
    | .zero_text (tsRoom := room_) (mss_ok := mssRun) (ts_ok := room) (text_run := textRun) (text_zero := zero) .. =>
      have room := (TcpEffect.ts_byte_room_effect iR iM eR eM row _).mp room
      cases textRun with
      | no_room noRoom =>
        unfold TcpEffect.planNewTxHasRoom at noRoom
        simp only [goes.text, decide_true, Bool.true_and, decide_eq_false_iff_not] at noRoom
        have none_ : room_ = 0#u64 := UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos noRoom)
        rw [none_] at room
        exact room
      | @direct chosen _ hasRoom sendable raw _ =>
        exfalso
        apply zero
        show (0#u64 : U64).val < _
        have none_ : (0#u64 : U64).val = 0 := rfl
        unfold TcpEffect.planNewTxHasRoom at hasRoom
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hasRoom
        have left_ : (0#u64 : U64).val < _ := hasRoom.2
        have positive := (data_mss_cold_bounds mssRun).2 goes.mssPos
        obtain ⟨bound, longest, atMost⟩ := data_mss_cold_le mssRun
        have raw := TcpEffect.min64_val raw
        have : 0 < chosen.val := by
          split at sendable
          · exact goes.counted longest positive atMost sendable
          · exact goes.fits longest positive atMost sendable
        omega
      | sack_cwnd_full _ _ _ fast => simp [slow] at fast
      | sack_capped _ _ _ fast => simp [slow] at fast
  exact go _ ((TcpEffect.plan_new_tx_effect iR iM eR eM row _ counted _).mp run) rfl

private theorem cold_tx_clear {mask : U8} (clear : mask &&& TcpEffect.planNewColdMask = 0#u8) :
    mask &&& conn.COLD_TX = 0#u8 := by
  have part : conn.COLD_TX.val = TcpEffect.planNewColdMask.val &&& conn.COLD_TX.val := by
    rw [TcpEffect.planNewColdMask_eq, conn.COLD_TX_eq]; decide
  refine UScalar.eq_of_val_eq ?_
  rw [UScalar.val_and, part, ← Nat.land_assoc, ← UScalar.val_and, clear]
  exact Nat.zero_and _

theorem TextFits.new_ (goes : TextFits iR iM eR eM row)
    (run : output.Conn.plan_no_resend iR iM eR eM row = ok .Held) : StampSpent row := by
  have some_ : 0 < (TcpEffect.unsentOf row).val := goes.text
  have same {unsent : U64} (read : conn.Conn.unsent iR iM eR eM row = ok unsent) : TcpEffect.unsentOf row = unsent :=
    ok_inj ((conn.Conn.unsent_eq iR iM eR eM row).symm.trans read)
  match (TcpEffect.plan_no_resend_effect iR iM eR eM row _).mp run with
  | .ack_only (seg_ok := seg) .. => exact absurd seg TcpEffect.segment_or_nothing_not_held
  | .warm_zero (unsent_zero := none_) .. => rw [same none_] at some_; exact absurd some_ (Nat.lt_irrefl 0)
  | .warm_pos (unsent_ok := read) (not_cold := hot) (sendable_ok := sendable) (text_ok := planned) .. =>
    obtain rfl := same read
    have hot := TcpEffect.data_mss_hot iR iM eR eM row (cold_tx_clear hot)
    exact (new_text_not_held (goes.fits hot goes.mssPos (Nat.le_refl _) sendable) planned).elim
  | .cold (unsent_ok := read) (cold_ok := cold) .. =>
    obtain rfl := same read
    match (TcpEffect.plan_new_cold_effect iR iM eR eM row _ _).mp cold with
    | .tx (tx_ok := tx) .. => exact goes.new_tx tx
    | .initial (initial_ok := initial) .. =>
      match (TcpEffect.plan_new_initial_effect iR iM eR eM row _ _).mp initial with
      | .cold_tx (tx_ok := tx) .. => exact goes.new_tx tx
      | .hot_pos (clear := hot) (counted_ok := counted) (text_ok := planned) .. =>
        have hot := TcpEffect.data_mss_hot iR iM eR eM row hot
        exact (new_text_not_held (goes.counted hot goes.mssPos (Nat.le_refl _) counted) planned).elim
      | .hot_zero (zero := none_) .. => rw [none_] at some_; exact absurd some_ (Nat.lt_irrefl 0)

/-- With nothing in flight a retransmission carries no text. -/
theorem resend_no_text (una : row.incarnation.send.una = row.incarnation.send.max) (law : PoolProofs.Lawful eR eM)
    (sack : TcpLayerSackInv.SackBoardInv law row) (mss : row.incarnation.congestion.mss.val ≤ 65535)
    {plan : output.Plan} (run : output.Conn.plan_resend iR iM eR eM row = ok (some plan)) :
    plan.text.val = 0 := by
  have una := congrArg UScalar.val una
  cases (TcpEffect.plan_resend_effect iR iM eR eM row _).mp run with
  | lost _ lost =>
    have go : ∀ out, TcpEffect.PlanLostRun iR iM eR eM row out → out = some plan → plan.text.val = 0 := by
      intro out run same
      match run with
      | .no_hole .. | .blocked .. => cases same
      | .planned (from_ok := start) (edge_ok := edge) (hole_ok := hole) (has_hole := some_) .. =>
        exfalso
        obtain ⟨last, lastRun, lastLe⟩ := lost_edge_total eR eM law row sack mss (by omega)
        obtain rfl := ok_inj (lastRun.symm.trans edge)
        obtain ⟨from_, to_, holeRun, bounds⟩ := first_hole_total eR eM law row.sacked _ last sack.len_le
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (holeRun.symm.trans hole))
        have := bounds (Nat.lt_of_not_le some_)
        have := TcpEffect.max64_val start
        have := Nat.lt_of_not_le some_
        omega
    exact go _ ((TcpEffect.plan_lost_effect iR iM eR eM row _).mp lost) rfl
  | first _ first =>
    have go : ∀ out, TcpEffect.PlanFirstRun iR iM eR eM row out → out = some plan → plan.text.val = 0 := by
      intro out run same
      match run with
      | .dropped .. => cases same
      | .probe (probe := probe) .. =>
        exfalso
        unfold TcpEffect.planFirstZeroWinProbe at probe
        simp only [Bool.and_eq_true, decide_eq_true_eq] at probe
        have sent : row.incarnation.send.una.val < row.incarnation.send.max.val := probe.1.1.1.2
        omega
      | .planned (from_ok := start) (hole_ok := hole) (span := span) (min1_ok := first) (min2_ok := second)
          (again_ok := again) .. =>
        cases same
        rw [(TcpEffect.plan_again_fields iR iM eR eM again).2]
        have first := TcpEffect.min64_val first
        have second := TcpEffect.min64_val second
        cases span with
        | hole has _ _ _ _ =>
          exfalso
          unfold TcpEffect.planFirstHasHole at has
          simp only [Bool.and_eq_true, decide_eq_true_eq] at has
          obtain ⟨from_, to_, holeRun, bounds⟩ := first_hole_total eR eM law row.sacked _ _ sack.len_le
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (holeRun.symm.trans hole))
          have := bounds has.2
          have := TcpEffect.max64_val start
          have : from_.val < to_.val := has.2
          omega
        | no_hole _ sent avail =>
          have := sub0_val sent
          have := TcpEffect.min64_val avail
          omega
    exact go _ ((TcpEffect.plan_first_effect iR iM eR eM row _).mp first) rfl

private theorem open_held (una : row.incarnation.send.una = row.incarnation.send.max)
    (new_ : output.Conn.plan_no_resend iR iM eR eM row = ok .Held → StampSpent row) (law : PoolProofs.Lawful eR eM)
    (sack : TcpLayerSackInv.SackBoardInv law row) (mss : row.incarnation.congestion.mss.val ≤ 65535)
    (retryEnd : row.flight.retry_end.val ≤ row.incarnation.send.max.val)
    (run : output.Conn.plan_open iR iM eR eM row = ok .Held) : StampSpent row := by
  cases (TcpEffect.plan_open_effect iR iM eR eM row _).mp run with
  | syn _ _ run => exact absurd run TcpEffect.segment_or_nothing_not_held
  | fresh _ _ _ run => exact new_ run
  | pathRetryHeld _ _ _ retry capped _ =>
    exfalso
    have positive := TcpEffect.stamp_held_text_positive iR iM eR eM capped
    obtain ⟨_, _, start, _, last, _⟩ := TcpLayerFlight.plan_path_retry_retry_bounds retry positive
    have := congrArg UScalar.val una
    omega
  | owed _ _ run =>
    match (TcpEffect.plan_owed_effect iR iM eR eM row _).mp run with
    | .none (new_ok := run) .. => exact new_ run
    | .held (resend_some := selected) (held_true := capped) .. =>
      have positive := TcpEffect.stamp_held_text_positive iR iM eR eM capped
      have := resend_no_text una law sack mss selected
      omega

/-- With nothing in flight the planner holds what waits only where `plan_no_resend` does. -/
theorem held_of_new (una : row.incarnation.send.una = row.incarnation.send.max)
    (new_ : output.Conn.plan_no_resend iR iM eR eM row = ok .Held → StampSpent row) (law : PoolProofs.Lawful eR eM)
    (sack : TcpLayerSackInv.SackBoardInv law row) (mss : row.incarnation.congestion.mss.val ≤ 65535)
    (retryEnd : row.flight.retry_end.val ≤ row.incarnation.send.max.val)
    (run : output.Conn.plan iR iM eR eM row = ok .Held) : StampSpent row := by
  cases (TcpEffect.plan_effect iR iM eR eM row _).mp run with
  | ack _ _ run => exact absurd run TcpEffect.segment_or_nothing_not_held
  | syn _ _ run => exact absurd run TcpEffect.segment_or_nothing_not_held
  | synReceived _ held =>
    cases (TcpEffect.plan_syn_received_effect _ _ _ _ _ _).mp held with
    | syn _ _ run => exact absurd run TcpEffect.segment_or_nothing_not_held
    | ack _ _ _ run => exact absurd run TcpEffect.segment_or_nothing_not_held
  | opened _ run => exact open_held una new_ law sack mss retryEnd run

/-- **A planner that holds text the window lets go has no timestamp octet left in this millisecond.** -/
theorem held_fits (goes : TextFits iR iM eR eM row) (law : PoolProofs.Lawful eR eM)
    (sack : TcpLayerSackInv.SackBoardInv law row) (mss : row.incarnation.congestion.mss.val ≤ 65535)
    (retryEnd : row.flight.retry_end.val ≤ row.incarnation.send.max.val)
    (run : output.Conn.plan iR iM eR eM row = ok .Held) : StampSpent row :=
  held_of_new goes.una goes.new_ law sack mss retryEnd run

end TcpLayerTopTimersPlan
