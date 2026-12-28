import TcpLayer.Lemmas.Timers.Plan.PlanNeNothingOfUnsentPos
import TcpLayer.Effect.Output.PlanLimitedTransmit
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.PlanPathRetry
import TcpLayer.Effect.Output.FinGoes
import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.User.SynUnsent
import TcpLayer.Lemmas.Timers.OfferRow.ResumeSettled

/-! # A row with nothing to plan has nothing to plan at any time

The planner reads the row's clock for the timestamp octets of its millisecond,
for the persist deadline of text and for that of a queued FIN. It answers
`Nothing` only without text and without a FIN still to go, so none of the three
decides, and the answer is the same at every clock. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect

set_option autoImplicit false

namespace TcpLayerTopTimersPlan

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row : conn.Conn B E} {unsent : U64}

private theorem idle_of_answer {r : output.Planned}
    (is : (if waitsWith row unsent then output.Planned.Held else output.Planned.Nothing) = r)
    (nothing : r = .Nothing) : waitsWith row unsent = false := by
  cases waits : waitsWith row unsent with
  | false => rfl
  | true => rw [waits, nothing] at is; cases is

private theorem idle_parts (idle : waitsWith row unsent = false) :
    unsent = 0#u64 ∧ finUnsent row = false := by
  simp only [waitsWith, Bool.or_eq_false_iff, decide_eq_false_iff_not] at idle
  refine ⟨UScalar.eq_of_val_eq ?_, idle.2⟩
  have : ¬ 0 < unsent.val := idle.1
  change unsent.val = 0
  omega

private theorem fin_stays (t text : U64) (done : finUnsent row = false) :
    output.Conn.fin_goes iR iM eR eM { row with now := t } text unsent = ok false := by
  rw [fin_goes_eq]
  unfold finUnsent at done
  unfold finGoesValue
  cases fin : row.incarnation.send.fin with
  | None => rfl
  | Queued => simp [fin] at done
  | Sent at_ => rw [fin] at done; simp only at done; simp only [done, Bool.false_and]

private theorem answer (idle : waitsWith row unsent = false) :
    (if waitsWith row unsent then output.Planned.Held else output.Planned.Nothing) = .Nothing := by
  rw [idle]; rfl

private theorem text_any (t text : U64) {out : output.Planned}
    (run : PlanNewTextRun iR iM eR eM row unsent text out) (nothing : out = .Nothing) :
    output.Conn.plan_new_text iR iM eR eM { row with now := t } unsent text = ok .Nothing := by
  cases run with
  | no_ack fin_ok no_seg persist_ok no_persist no_ka ack_none =>
    have idle := idle_of_answer rfl nothing
    obtain ⟨rfl, done⟩ := idle_parts idle
    obtain ⟨due, reads⟩ := TcpLayerTier1.reached_ok row.incarnation.timers.persist t
    have noText : decide (text > 0#u64) = false := (Bool.or_eq_false_iff.mp no_seg).1
    refine (plan_new_text_effect iR iM eR eM _ _ _ _).mpr ?_
    have goes : PlanNewTextRun iR iM eR eM { row with now := t } 0#u64 text
        (if waitsWith row 0#u64 then .Held else .Nothing) :=
      .no_ack (fin_stays t text done) (by rw [noText]; rfl) reads
        (by simp [planNewTextPersistGuard]) no_ka ack_none
    rwa [answer idle] at goes
  | _ => cases nothing

private theorem tx_tail_any (t mss room room' : U64) (holds : Bool) {out : output.Planned}
    (run : PlanNewTxTail iR iM eR eM row unsent mss room holds out) (nothing : out = .Nothing) :
    waitsWith row unsent = false ∧
      PlanNewTxTail iR iM eR eM { row with now := t } unsent mss room' holds .Nothing := by
  cases run with
  | no_ack persist_ok no_persist no_ka ack_none =>
    have idle := idle_of_answer rfl nothing
    obtain ⟨rfl, _⟩ := idle_parts idle
    obtain ⟨due, reads⟩ := TcpLayerTier1.reached_ok row.incarnation.timers.persist t
    refine ⟨idle, ?_⟩
    have goes : PlanNewTxTail iR iM eR eM { row with now := t } 0#u64 mss room' holds
        (if waitsWith row 0#u64 then .Held else .Nothing) :=
      .no_ack reads (by simp [planNewTxPersistGuard]) no_ka ack_none
    rwa [answer idle] at goes
  | _ => cases nothing

private theorem ecn_tail_any (t : U64) {out : output.Planned}
    (run : PlanEcnHoldTail iR iM eR eM row unsent out) (nothing : out = .Nothing) :
    waitsWith row unsent = false ∧
      PlanEcnHoldTail iR iM eR eM { row with now := t } unsent .Nothing := by
  cases run with
  | no_ack fin_ok no_fin no_ka ack_none =>
    have idle := idle_of_answer rfl nothing
    refine ⟨idle, ?_⟩
    have goes : PlanEcnHoldTail iR iM eR eM { row with now := t } unsent
        (if waitsWith row unsent then .Held else .Nothing) :=
      .no_ack (fin_stays t 0#u64 (idle_parts idle).2) (Bool.and_false _) no_ka ack_none
    rwa [answer idle] at goes
  | _ => cases nothing

private theorem ecn_any (t : U64) {out : output.Planned}
    (run : PlanEcnHoldRun iR iM eR eM row unsent out) (nothing : out = .Nothing) :
    output.Conn.plan_ecn_hold iR iM eR eM { row with now := t } unsent = ok .Nothing := by
  obtain ⟨room', reads⟩ := ts_byte_room_total iR iM eR eM { row with now := t }
  refine (plan_ecn_hold_effect iR iM eR eM _ _ _).mpr ?_
  cases run with
  | data => cases nothing
  | zero_text mss_ok ts_ok room_ok can_send avail_ok min1_ok min2_ok text_zero tail_run =>
    obtain ⟨rfl, _⟩ := idle_parts (ecn_tail_any t tail_run nothing).1
    simp [ecnHoldCanSend] at can_send
  | no_room mss_ok ts_ok room_ok cannot_send tail_run =>
    obtain ⟨idle, tail⟩ := ecn_tail_any t tail_run nothing
    obtain ⟨rfl, _⟩ := idle_parts idle
    exact .no_room mss_ok reads room_ok (by simp [ecnHoldCanSend]) tail

private theorem tx_any (t : U64) (counted : Bool) {out : output.Planned}
    (run : PlanNewTxRun iR iM eR eM row unsent counted out) (nothing : out = .Nothing) :
    output.Conn.plan_new_tx iR iM eR eM { row with now := t } unsent counted = ok .Nothing := by
  obtain ⟨room', reads⟩ := ts_byte_room_total iR iM eR eM { row with now := t }
  refine (plan_new_tx_effect iR iM eR eM _ _ _ _).mpr ?_
  cases run with
  | send => cases nothing
  | ecn_hold hold ecn_ok =>
    exact .ecn_hold hold (ecn_any t ((plan_ecn_hold_effect iR iM eR eM _ _ _).mp ecn_ok) nothing)
  | zero_text no_hold mss_ok ts_ok ep_holds_ok ep_rep_ok can_send text_run fin_ok text_zero tail_run =>
    obtain ⟨idle, tail⟩ := tx_tail_any t _ _ room' _ tail_run nothing
    obtain ⟨rfl, done⟩ := idle_parts idle
    exact .zero_text no_hold mss_ok reads ep_holds_ok ep_rep_ok can_send
      (.no_room (by simp [planNewTxHasRoom])) (fin_stays t 0#u64 done) (by decide) tail
  | held_by_ep no_hold mss_ok ts_ok ep_holds_ok ep_rep_ok cannot_send tail_run =>
    exact .held_by_ep no_hold mss_ok reads ep_holds_ok ep_rep_ok cannot_send
      (tx_tail_any t _ _ room' _ tail_run nothing).2

private theorem limited_any (t : U64) {plan : Option output.Plan}
    (run : PlanLimitedTransmitRun iR iM eR eM row 0#u64 plan) (none : plan = .none) :
    output.Conn.plan_limited_transmit iR iM eR eM { row with now := t } 0#u64 = ok .none := by
  obtain ⟨room', reads⟩ := ts_byte_room_total iR iM eR eM { row with now := t }
  refine (plan_limited_transmit_effect iR iM eR eM _ _ _).mpr ?_
  cases run with
  | planned => cases none
  | no_credit credit => exact .no_credit credit
  | skipped credit flight_ok counted_ok pipe_ok skip => exact .skipped credit flight_ok counted_ok pipe_ok skip
  | blocked credit flight_ok counted_ok pipe_ok no_skip mss_ok umin_ok ts_ok text_ok two limit room_ok queued_ok =>
    have least (x : U64) : seq.min64 0#u64 x = ok 0#u64 := by
      rw [min64_eq]
      exact congrArg ok (UScalar.eq_of_val_eq (by rw [lesser_val]; exact Nat.zero_min _))
    exact .blocked credit flight_ok counted_ok pipe_ok no_skip mss_ok (least _) reads (least _) two limit room_ok
      queued_ok (by simp [planLimitedTransmitBlocked])

private theorem initial_any (t : U64) {out : output.Planned}
    (run : PlanNewInitialRun iR iM eR eM row 0#u64 out) (nothing : out = .Nothing) :
    output.Conn.plan_new_initial iR iM eR eM { row with now := t } 0#u64 = ok .Nothing := by
  refine (plan_new_initial_effect iR iM eR eM _ _ _).mpr ?_
  cases run with
  | cold_tx set tx_ok =>
    exact .cold_tx set (tx_any t true ((plan_new_tx_effect iR iM eR eM _ _ _ _).mp tx_ok) nothing)
  | hot_pos clear pos => exact absurd pos (by decide)
  | hot_zero clear zero text_ok =>
    exact .hot_zero clear zero (text_any t _ ((plan_new_text_effect iR iM eR eM _ _ _ _).mp text_ok) nothing)

private theorem cold_any (t : U64) {out : output.Planned}
    (run : PlanNewColdRun iR iM eR eM row 0#u64 out) (nothing : out = .Nothing) :
    output.Conn.plan_new_cold iR iM eR eM { row with now := t } 0#u64 = ok .Nothing := by
  refine (plan_new_cold_effect iR iM eR eM _ _ _).mpr ?_
  have limited (none : output.Conn.plan_limited_transmit iR iM eR eM row 0#u64 = ok .none) :=
    limited_any t ((plan_limited_transmit_effect iR iM eR eM _ _ _).mp none) rfl
  cases run with
  | limited_transmit => cases nothing
  | initial lt_none iw_set initial_ok =>
    exact .initial (limited lt_none) iw_set
      (initial_any t ((plan_new_initial_effect iR iM eR eM _ _ _).mp initial_ok) nothing)
  | tx lt_none iw_clear tx_ok =>
    exact .tx (limited lt_none) iw_clear
      (tx_any t false ((plan_new_tx_effect iR iM eR eM _ _ _ _).mp tx_ok) nothing)

private theorem new_any (t : U64) (idle : conn.Conn.unsent iR iM eR eM row = ok 0#u64)
    (run : output.Conn.plan_no_resend iR iM eR eM row = ok .Nothing) :
    output.Conn.plan_no_resend iR iM eR eM { row with now := t } = ok .Nothing := by
  refine (plan_no_resend_effect iR iM eR eM _ _).mpr ?_
  cases (plan_no_resend_effect iR iM eR eM _ _).mp run with
  | ack_only unsent_zero no_fin no_keep_alive ack_ok seg_ok =>
    exact .ack_only unsent_zero no_fin no_keep_alive ack_ok seg_ok
  | cold unsent_ok not_ack_only is_cold cold_ok =>
    obtain rfl := Library.ok_inj (unsent_ok.symm.trans idle)
    exact .cold idle not_ack_only is_cold
      (cold_any t ((plan_new_cold_effect iR iM eR eM _ _ _).mp cold_ok) rfl)
  | warm_zero unsent_zero not_ack_only not_cold text_ok =>
    exact .warm_zero unsent_zero not_ack_only not_cold
      (text_any t _ ((plan_new_text_effect iR iM eR eM _ _ _ _).mp text_ok) rfl)
  | warm_pos unsent_ok unsent_pos =>
    obtain rfl := Library.ok_inj (unsent_ok.symm.trans idle)
    exact absurd unsent_pos (by decide)

/-- A row whose planner answers `Nothing` is answered so at any clock. -/
theorem plan_nothing_any_time (t : U64)
    (run : output.Conn.plan iR iM eR eM row = ok .Nothing) :
    output.Conn.plan iR iM eR eM { row with now := t } = ok .Nothing := by
  obtain ⟨u, reads, _⟩ := unsent_total iR iM eR eM row
  refine (plan_effect iR iM eR eM _ _).mpr ?_
  cases (plan_effect iR iM eR eM _ _).mp run with
  | ack state ack seg => exact .ack state ack seg
  | syn state syn seg => exact .syn state syn seg
  | synReceived state received =>
    refine .synReceived state ((plan_syn_received_effect iR iM eR eM _ _).mpr ?_)
    cases (plan_syn_received_effect iR iM eR eM _ _).mp received with
    | syn atIss syn seg => exact .syn atIss syn seg
    | ack past noFin ack seg => exact .ack past noFin ack seg
  | opened state opened =>
    have zero : conn.Conn.unsent iR iM eR eM row = ok 0#u64 := by
      cases waits : waitsWith row u with
      | true => exact (plan_ne_nothing_of_waits iR iM eR eM row u state reads waits run).elim
      | false => rw [reads, (idle_parts waits).1]
    refine .opened state ((plan_open_effect iR iM eR eM _ _).mpr ?_)
    cases (plan_open_effect iR iM eR eM _ _).mp opened with
    | syn atIss syn seg => exact .syn atIss syn seg
    | owed past resend owed =>
      refine .owed past resend ((plan_owed_effect iR iM eR eM _ _).mpr ?_)
      cases (plan_owed_effect iR iM eR eM _ _).mp owed with
      | none resend_none new_ok => exact .none resend_none (new_any t zero new_ok)
    | fresh past noResend noPathRetry fresh =>
      exact .fresh past noResend noPathRetry (new_any t zero fresh)

/-- `plan_row` at any time on a row with nothing to plan, no SYN left to seat and its wait settled
settles the row and moves only its clock, not at all at its own time. -/
theorem plan_row_nothing_any_time {key : Array U8 32#usize} {micros : Std.U64} {built : output.Built} (now : U64)
    (seated : user.Conn.syn_unsent iR iM eR eM row = ok false)
    (settled : output.Conn.resume_wait iR iM eR eM row = ok row)
    (run : output.Conn.plan iR iM eR eM row = ok .Nothing) :
    ∃ t, (row.now = now → t = row.now) ∧
      plan_row iR iM eR eM row key micros built now = ok (0#u8, { row with owes := false, now := t }, built) := by
  have seatedAt (t : U64) : user.Conn.syn_unsent iR iM eR eM { row with now := t } = ok false := by
    rw [syn_unsent_eq] at seated ⊢
    exact seated
  refine ⟨if now > row.now then now else row.now, fun same => by rw [same, ite_self], ?_⟩
  rw [plan_row_eq]
  split <;> simp only [bind_ok, seatedAt, TcpLayerTopTimersOfferRow.resume_wait_at _ settled, plan_nothing_any_time _ run, Bool.false_eq_true, ↓reduceIte]

#print axioms plan_nothing_any_time
#print axioms plan_row_nothing_any_time

end TcpLayerTopTimersPlan
