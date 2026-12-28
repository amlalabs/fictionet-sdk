import TcpLayer.Effect.Output.FinGoes
import TcpLayer.Lemmas.Timers.Plan.HeldFits

/-! # A planner that holds what the persist timer lets go has no timestamp octets left

Once the persist timer has run out with nothing in flight, text goes as a probe and a queued FIN goes at SND.UNA
(RFC 9293 3.8.6.1). Outside fast recovery and an ECN hold the planner then answers `Held` only when the octets of
this millisecond are used up (`held_due`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersPlan

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- Nothing is in flight, text or a FIN waits, and the persist timer has run out. -/
structure ProbeDue (row : conn.Conn B E) : Prop where
  una : row.incarnation.send.una = row.incarnation.send.max
  next : row.incarnation.send.next = row.incarnation.send.una
  waits : 0 < row.send_buffer.len.val ∨ row.incarnation.send.fin = .Queued
  due : row.incarnation.timers.persist.val ≤ row.now.val
  runs : row.incarnation.timers.persist.val < seq.FAR.val
  noHold : row.incarnation.ecn.timer_hold = false
  notFast : row.incarnation.congestion.recovery ≠ .Fast
  mssPos : 0 < row.incarnation.agreed.send_mss.val

variable {row : conn.Conn B E}

theorem ProbeDue.reached (probe : ProbeDue row) {answer : Bool}
    (run : seq.reached row.incarnation.timers.persist row.now = ok answer) : answer = true := by
  rw [TcpLayerTier1.seq_reached_eq] at run
  exact (ok_inj run).symm.trans (decide_eq_true ⟨probe.due, probe.runs⟩)

/-- With no text left to go the FIN goes. -/
theorem ProbeDue.fin (probe : ProbeDue row) {unsent : U64} (read : conn.Conn.unsent iR iM eR eM row = ok unsent)
    (none_ : ¬ unsent > 0#u64) : output.Conn.fin_goes iR iM eR eM row 0#u64 unsent = ok true := by
  obtain ⟨u, run, value⟩ := unsent_total iR iM eR eM row
  obtain rfl := ok_inj (run.symm.trans read)
  have next := congrArg UScalar.val probe.next
  have zero : (0#u64 : U64).val = 0 := rfl
  have empty : u.val = 0 := Nat.eq_zero_of_not_pos none_
  obtain rfl : u = 0#u64 := UScalar.eq_of_val_eq empty
  have queued := probe.waits.resolve_left (by omega)
  have at_ : core.num.U64.saturating_add row.incarnation.send.next 0#u64 = row.incarnation.send.una :=
    UScalar.eq_of_val_eq (by
      rw [Library.u64_saturating_add_val, zero]
      have := row.incarnation.send.next.hBounds
      scalar_tac)
  rw [TcpEffect.fin_goes_eq]
  unfold TcpEffect.finGoesValue TcpEffect.finDue
  simp [queued, at_, probe.due, probe.runs]

theorem ProbeDue.new_text (probe : ProbeDue row) {unsent text : U64}
    (read : conn.Conn.unsent iR iM eR eM row = ok unsent) (none_ : ¬ unsent > 0#u64 → text = 0#u64)
    (run : output.Conn.plan_new_text iR iM eR eM row unsent text = ok .Held) : False := by
  have go : ∀ out, TcpEffect.PlanNewTextRun iR iM eR eM row unsent text out → out = .Held → False := by
    intro out run same
    match run with
    | .segment .. | .persist .. | .keep_alive .. | .ack .. => cases same
    | .no_ack (fin_ok := fin) (no_seg := idle) (persist_ok := persist) (no_persist := stopped) .. =>
      obtain rfl := probe.reached persist
      have some_ : unsent > 0#u64 := Classical.not_not.mp fun empty => by
        obtain rfl := none_ empty
        rw [← ok_inj ((probe.fin read empty).symm.trans fin)] at idle
        cases (Bool.or_eq_false_iff.mp idle).2
      have mss : row.incarnation.agreed.send_mss > 0#u64 := probe.mssPos
      simp [TcpEffect.planNewTextPersistGuard, probe.una, some_, mss] at stopped
  exact go _ ((TcpEffect.plan_new_text_effect iR iM eR eM row unsent text _).mp run) rfl

theorem ProbeDue.new_tx (probe : ProbeDue row) {unsent : U64} {counted : Bool}
    (read : conn.Conn.unsent iR iM eR eM row = ok unsent)
    (run : output.Conn.plan_new_tx iR iM eR eM row unsent counted = ok .Held) : StampSpent row := by
  have slow : TcpEffect.planNewTxInFast row = false := by
    have := probe.notFast
    unfold TcpEffect.planNewTxInFast
    split <;> simp_all
  have go : ∀ out, TcpEffect.PlanNewTxRun iR iM eR eM row unsent counted out → out = .Held → StampSpent row := by
    intro out run same
    match run with
    | .ecn_hold hold _ => exact absurd (hold.symm.trans probe.noHold) (by decide)
    | .send .. => cases same
    | .held_by_ep (cannot_send := cannot) .. => simp [TcpEffect.planNewTxCanSend, slow] at cannot
    | .zero_text (tsRoom := room_) (mss := mss) (text := text) (mss_ok := mssRun) (ts_ok := room) (text_run := textRun)
        (fin_ok := fin) (tail_run := tail) .. =>
      have some_ : unsent > 0#u64 := Classical.not_not.mp fun empty => by
        have none_ : text = 0#u64 := by
          cases textRun <;> first | rfl | simp_all [TcpEffect.planNewTxHasRoom]
        rw [none_] at fin
        cases ok_inj ((probe.fin read empty).symm.trans fin)
      cases tail with
      | persist_probe | keep_alive | ack => cases same
      | no_ack persist stopped =>
        obtain rfl := probe.reached persist
        have mss : mss > 0#u64 := (data_mss_cold_bounds mssRun).2 probe.mssPos
        have none_ : ¬ room_ > 0#u64 := by
          simpa [TcpEffect.planNewTxPersistGuard, slow, probe.una, some_, mss] using stopped
        obtain rfl : room_ = 0#u64 := UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos none_)
        exact (TcpEffect.ts_byte_room_effect iR iM eR eM row _).mp room
  exact go _ ((TcpEffect.plan_new_tx_effect iR iM eR eM row unsent counted _).mp run) rfl

theorem ProbeDue.new_ (probe : ProbeDue row)
    (run : output.Conn.plan_no_resend iR iM eR eM row = ok .Held) : StampSpent row := by
  match (TcpEffect.plan_no_resend_effect iR iM eR eM row _).mp run with
  | .ack_only (seg_ok := seg) .. => exact absurd seg TcpEffect.segment_or_nothing_not_held
  | .warm_zero (unsent_zero := read) (text_ok := planned) .. =>
    exact (probe.new_text read (fun _ => rfl) planned).elim
  | .warm_pos (unsent_ok := read) (unsent_pos := some_) (text_ok := planned) .. =>
    exact (probe.new_text read (fun none_ => absurd some_ none_) planned).elim
  | .cold (unsent_ok := read) (cold_ok := cold) .. =>
    match (TcpEffect.plan_new_cold_effect iR iM eR eM row _ _).mp cold with
    | .tx (tx_ok := tx) .. => exact probe.new_tx read tx
    | .initial (initial_ok := initial) .. =>
      match (TcpEffect.plan_new_initial_effect iR iM eR eM row _ _).mp initial with
      | .cold_tx (tx_ok := tx) .. => exact probe.new_tx read tx
      | .hot_pos (pos := some_) (text_ok := planned) .. =>
        exact (probe.new_text read (fun none_ => absurd some_ none_) planned).elim
      | .hot_zero (text_ok := planned) .. => exact (probe.new_text read (fun _ => rfl) planned).elim

/-- **A planner that holds what a persist timer that ran out lets go has no timestamp octet left in this
millisecond.** -/
theorem held_due (probe : ProbeDue row) (law : PoolProofs.Lawful eR eM)
    (sack : TcpLayerSackInv.SackBoardInv law row) (mss : row.incarnation.congestion.mss.val ≤ 65535)
    (retryEnd : row.flight.retry_end.val ≤ row.incarnation.send.max.val)
    (run : output.Conn.plan iR iM eR eM row = ok .Held) : StampSpent row :=
  held_of_new probe.una probe.new_ law sack mss retryEnd run

end TcpLayerTopTimersPlan
