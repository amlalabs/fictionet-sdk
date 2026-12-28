import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Output.ArmPersist
import TcpLayer.Effect.Output.Build
import TcpLayer.Effect.Output.FullHeaderLen
import TcpLayer.Effect.Output.Hold
import TcpLayer.Effect.Output.Options
import TcpLayer.Effect.Output.Outgoing
import TcpLayer.Effect.Output.SackBlocksCap
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.RetransAllowed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Quiet.OfferNoneOwed
import TcpLayer.Lemmas.Timers.Quiet.PlannedQuiet
import TcpLayer.Lemmas.Timers.Quiet.BuildSome
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.Output.ResumeWait
import TcpLayer.Effect.Tcp.OfferReset
import TcpLayer.Effect.Output.Probing

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRecoverable TcpLayerTopTimersWake
open TcpLayerStepClock TcpLayerTopTimersProgress TcpLayerTopTimersBurstRows
  TcpLayerTopTimersBurstHost TcpLayerTopTimersDeferred
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec sub0_val)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersQuiet

/-!
# Phase 4 (`TcpLayerTopTimersQuiet`): post-`none` quietness, Clause 4 advance, and `o = none` `OnTime`

Proves:
1. **`build_some_of_fits`**: whenever `output.Conn.plan c = ok (.Segment pl)` on a row whose
   send MSS, Timestamps octets and fixed header fit 65515 octets, `output.Conn.build c pl ≠ ok none`.
2. **`tick_quiet_timers`** + **`plan_segment_of_persist_due`** + **`offer_none_quiet`**:
   whenever `Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (none, s1)` on a non-deferred well-formed row
   with `s.owed_len = 0#usize` and `0 < cap`, the updated row `row'` satisfies:
   - `row'.owes = false` (hence `¬ Hot row' p` for every `p`),
   - `max s.clock.val (callTime now) < seq.FAR.val → max s.clock.val (callTime now) < row'.timers.wake.val`,
   - `row'.timers.ack ≠ seq.FAR → max s.clock.val (callTime now) < row'.timers.ack.val`.
3. **`choose_len_none_quiet`**: lifts `offer_none_quiet` across all three `choose_len` loops
   (`choose_rows_cold_loop`, `choose_len_loop0`, `choose_len_loop1`).
4. **`progress_clause4_quiet`**: discharges `hquiet` of `progress_clause4_advance`.
5. **`prepare_none_onTime`** & **`prepare_none_not_due`**: proves `OnTime r l es (clock + 1) clock`
   and `¬ r.Due (l ++ es) clock` for the `o = none` branch of `MeetsRfc.prepare`.
-/

section QuietHost

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem plan_row_retry_source (row after : conn.Conn Bf Rn) (key : Array U8 32#usize) {micros : Std.U64}
    (built result : output.Built) (now : U64)
    (run : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row key micros built now = ok (PLAN_AGAIN, after, result)) :
    ∃ clock unsent seated planned,
      user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } = ok unsent ∧
      (if unsent then seat_syn_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } key micros now
        else ok { row with now := clock }) = ok seated ∧
      output.Conn.resume_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst seated = ok planned ∧
      output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst planned now = ok (true, after) := by
  have zero : (0#u8 : U8) ≠ PLAN_AGAIN := by rewrite [PLAN_AGAIN_eq]; decide
  have one : (1#u8 : U8) ≠ PLAN_AGAIN := by rewrite [PLAN_AGAIN_eq]; decide
  simp only [TcpEffect.plan_row_eq] at run
  obtain ⟨clock, _, run⟩ := bind_ok_inv run
  obtain ⟨_, asked, run⟩ := bind_ok_inv run
  obtain ⟨_, seat, run⟩ := bind_ok_inv run
  obtain ⟨_, resume, run⟩ := bind_ok_inv run
  obtain ⟨plan, _, run⟩ := bind_ok_inv run
  cases plan with
  | Nothing => exact (zero (Prod.mk.inj (ok_inj run)).1).elim
  | Held =>
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    exact (zero (Prod.mk.inj (ok_inj run)).1).elim
  | Segment plan =>
    dsimp only at run
    by_cases hasText : plan.text > 0#u64
    case' neg =>
      rw [ite_eq_right hasText] at run
    case' pos =>
      rw [ite_eq_left hasText] at run
      obtain ⟨idle, _, run⟩ := bind_ok_inv run
      obtain ⟨rto, _, run⟩ := bind_ok_inv run
      by_cases idleDue : idle > rto
      case' neg =>
        rw [ite_eq_right idleDue] at run
      case' pos =>
        rw [ite_eq_left idleDue] at run
        obtain ⟨⟨again, restarted⟩, restart, run⟩ := bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        by_cases retry : again = true
        case' neg =>
          rw [ite_eq_right retry] at run
        case' pos =>
          rw [ite_eq_left retry] at run
          have same := (Prod.mk.inj (Prod.mk.inj (ok_inj run)).2).1
          exact ⟨clock, _, _, _, asked, seat, resume, by rwa [retry, same] at restart⟩
    all_goals
      split at run
      · simp only [lift, bind_ok, TcpEffect.probing_eq] at run
        split at run
        · obtain ⟨allow, _, run⟩ := bind_ok_inv run
          cases allow with
          | true =>
            simp only [↓reduceIte] at run
            obtain ⟨out, _, run⟩ := bind_ok_inv run
            cases out with
            | none => exact (zero (Prod.mk.inj (ok_inj run)).1).elim
            | some _ => exact (one (Prod.mk.inj (ok_inj run)).1).elim
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at run
            obtain ⟨_, _, run⟩ := bind_ok_inv run
            obtain ⟨_, _, run⟩ := bind_ok_inv run
            obtain ⟨ack, _, run⟩ := bind_ok_inv run
            cases ack with
            | none => exact (zero (Prod.mk.inj (ok_inj run)).1).elim
            | some _ =>
              obtain ⟨out, _, run⟩ := bind_ok_inv run
              cases out with
              | none => exact (zero (Prod.mk.inj (ok_inj run)).1).elim
              | some _ => exact (one (Prod.mk.inj (ok_inj run)).1).elim
        · obtain ⟨out, _, run⟩ := bind_ok_inv run
          cases out with
          | none => exact (zero (Prod.mk.inj (ok_inj run)).1).elim
          | some _ => exact (one (Prod.mk.inj (ok_inj run)).1).elim
      · obtain ⟨out, _, run⟩ := bind_ok_inv run
        cases out with
        | none => exact (zero (Prod.mk.inj (ok_inj run)).1).elim
        | some _ => exact (one (Prod.mk.inj (ok_inj run)).1).elim

theorem plan_row_retry_facts (eff now : U64) (row after : conn.Conn Bf Rn)
    (key : Array U8 32#usize) {micros : Std.U64} (built result : output.Built)
    (run : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row key micros built now = ok (PLAN_AGAIN, after, result)) :
    ∃ limit, congestion.initial_window row.incarnation.congestion.mss = ok limit ∧
      after.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
      after.incarnation.congestion.ssthresh = row.incarnation.congestion.ssthresh ∧
      after.incarnation.congestion.cwnd.val = limit.val ∧
      after.incarnation.congestion.cwnd.val < row.incarnation.congestion.cwnd.val ∧
      (TickedQuiet mem eff row → row.owes = true → row.reset = .None →
        TickedQuiet mem eff after ∧ after.owes = true ∧ after.reset = .None) := by
  obtain ⟨_, _, _, planned, asked, seat, resume, retry⟩ := plan_row_retry_source mem row after key built result now run
  obtain ⟨cwnd, cc, limit, frame, window, cap, reduced⟩ := idle_retry_frame mem planned after now retry
  obtain ⟨recover, same⟩ := planned_congestion asked seat resume
  rw [same] at window reduced
  rw [frame]
  refine ⟨limit, window, congrArg (·.mss) same, congrArg (·.ssthresh) same, cap, reduced, fun quiet owes unreset => ?_⟩
  obtain ⟨⟨ack, wake, rto, mss, reset, wakeEq, waits⟩, kept⟩ :=
    planned_tickedQuiet quiet owes unreset asked seat resume
  exact ⟨⟨ack, wake, rto, mss, reset, wakeEq, waits.closed, waits.opened⟩, kept⟩

theorem plan_row_readback (row row3 : conn.Conn Bf Rn)
    (key : Array U8 32#usize) {micros : Std.U64} (built built' : output.Built) (now : U64) (res : U8)
    (hplan : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row key micros built now = ok (res, row3, built')) :
    PlanRowRetains mem row3 row res := by
  simp only [TcpEffect.plan_row_eq] at hplan
  obtain ⟨clock, readClock, hplan⟩ := bind_ok_inv hplan
  obtain ⟨bsyn, hbsyn, hplan⟩ := bind_ok_inv hplan
  obtain ⟨row_p, hrow_p, hplan⟩ := bind_ok_inv hplan
  have hcmp : PlanRowRetains mem row_p row res := by
    split at hrow_p
    · obtain ⟨_, _, seated, seatedRun, _, _, _, _, _, seatedEq⟩ :=
        TcpLayerTopTimersEmitRow.seat_syn_iss_spec _ _ _ _ { row with now := clock } key micros now
      obtain rfl := ok_inj (seatedRun.symm.trans hrow_p)
      rw [seatedEq]
      refine ⟨rfl, rfl, fun _ unsent => ?_, rfl⟩
      rw [TcpEffect.syn_unsent_eq] at hbsyn unsent
      cases ok_inj (hbsyn.symm.trans unsent)
      contradiction
    · obtain rfl := ok_inj hrow_p
      exact ⟨rfl, rfl, fun _ _ => rfl, rfl⟩
  obtain ⟨waited, waitRun, hplan⟩ := bind_ok_inv hplan
  have hcmp : PlanRowRetains mem waited row res := by
    obtain ⟨_, _, rfl⟩ := TcpEffect.resume_wait_shape waitRun
    exact ⟨hcmp.1, hcmp.2.1, hcmp.2.2.1, hcmp.2.2.2⟩
  obtain ⟨p, _, hplan⟩ := bind_ok_inv hplan
  cases p with
  | Segment plan =>
    dsimp only at hplan
    by_cases hasText : plan.text > 0#u64
    case' neg =>
      rw [ite_eq_right hasText] at hplan
      let planned := waited
      have unchanged : planned = waited := rfl
      rw [← unchanged] at hplan
      have hcmpPlanned : PlanRowRetains mem planned row res := hcmp
      clear_value planned
    case' pos =>
      rw [ite_eq_left hasText] at hplan
      obtain ⟨idle, _, hplan⟩ := bind_ok_inv hplan
      obtain ⟨rto, _, hplan⟩ := bind_ok_inv hplan
      by_cases idleDue : idle > rto
      case' neg =>
        rw [ite_eq_right idleDue] at hplan
        let planned := waited
        have unchanged : planned = waited := rfl
        rw [← unchanged] at hplan
        have hcmpPlanned : PlanRowRetains mem planned row res := hcmp
        clear_value planned
      case' pos =>
        rw [ite_eq_left idleDue] at hplan
        obtain ⟨⟨again, planned⟩, restart, hplan⟩ := bind_ok_inv hplan
        simp only [uncurry_apply_pair] at hplan
        obtain ⟨cwnd, cc, frame, bounded, lowered, _⟩ :=
          idle_plan_frame mem waited planned now again restart
        have hcmpPlanned : PlanRowRetains mem planned row res := by
          rw [frame]
          refine ⟨hcmp.1, hcmp.2.1, fun noRepeat unsent => ?_, hcmp.2.2.2⟩
          by_cases retry : again = true
          · rw [ite_eq_left retry] at hplan
            exact (noRepeat (Prod.mk.inj (ok_inj hplan)).1.symm).elim
          · have noDecrease : ¬ cwnd.val < waited.incarnation.congestion.cwnd.val := by
              intro decreased
              exact retry (lowered.trans (decide_eq_true decreased))
            have retained : cwnd = waited.incarnation.congestion.cwnd :=
              UScalar.eq_of_val_eq (by omega)
            rw [retained]
            exact hcmp.2.2.1 noRepeat unsent
        by_cases retry : again = true
        case' neg => rw [ite_eq_right retry] at hplan
        case' pos =>
          rw [ite_eq_left retry] at hplan
          obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan)
          exact hcmpPlanned
    all_goals
      split at hplan
      · simp only [lift, bind_ok, TcpEffect.probing_eq] at hplan
        split at hplan
        · obtain ⟨allow, _, hplan⟩ := bind_ok_inv hplan
          cases allow with
          | true =>
            simp only [↓reduceIte] at hplan
            obtain ⟨o, _, hplan⟩ := bind_ok_inv hplan
            cases o with
            | none => obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); exact hcmpPlanned
            | some _ => simp only [lift, bind_ok] at hplan; obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); exact hcmpPlanned
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hplan
            obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
            obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
            obtain ⟨ack, _, hplan⟩ := bind_ok_inv hplan
            cases ack with
            | none =>
              obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); exact hcmpPlanned
            | some ack =>
              obtain ⟨out, _, hplan⟩ := bind_ok_inv hplan
              cases out with
              | none =>
                obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); exact hcmpPlanned
              | some built =>
                simp only [lift, bind_ok] at hplan
                obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan)
                exact hcmpPlanned
        · obtain ⟨o, _, hplan⟩ := bind_ok_inv hplan
          cases o with
          | none => obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); exact hcmpPlanned
          | some _ => simp only [lift, bind_ok] at hplan; obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); exact hcmpPlanned
      · obtain ⟨o, _, hplan⟩ := bind_ok_inv hplan
        cases o with
        | none => obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); exact hcmpPlanned
        | some _ => simp only [lift, bind_ok] at hplan; obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); exact hcmpPlanned
  | Held =>
    obtain ⟨row_h, hhold, hplan⟩ := bind_ok_inv hplan
    obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan)
    match (TcpEffect.hold_effect _ _ _ _ { waited with owes := false } now _).mp hhold with
    | .mk (self1 := s_ap) (arm_ok := hap) .. =>
      have held : PlanRowRetains mem s_ap row res := by
        cases (TcpEffect.arm_persist_effect _ _ _ _ { waited with owes := false } now s_ap).mp hap <;> exact hcmp
      exact held
  | Nothing => obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); exact hcmp

private theorem plan_row_ticks_eq (row row3 : conn.Conn Bf Rn)
    (key : Array U8 32#usize) {micros : Std.U64} (built built' : output.Built) (now : U64) (res : U8)
    (hplan : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row key micros built now = ok (res, row3, built')) :
    ∀ time, TcpEffect.TickRuns row3 time ↔ TcpEffect.TickRuns row time := by
  obtain ⟨-, mask, -, timeout⟩ := plan_row_readback mem row row3 key built built' now res hplan
  intro time
  unfold TcpEffect.TickRuns
  rw [mask, timeout]

/-- `offerTail` returning `none` leaves a row that no tick is due for at `time` with none due:
it keeps `COLD_DEFERRED` and the user timeout of the row it planned. -/
theorem offerTail_none_preserves_deferred
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row row' : conn.Conn Bf Rn)
    (back0 : Option (conn.Conn Bf Rn) → Rw)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back0))
    (hrow' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row'))
    {time : U64} (hdef : ¬ TcpEffect.TickRuns row time)
    (h : offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back0 = ok (none, s1)) :
    ¬ TcpEffect.TickRuns row' time := by
  unfold offerTail at h
  split at h
  · obtain ⟨⟨r_rst, b1_rst⟩, hrst, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hrst_eq : r_rst = row.reset ∧ b1_rst = (match row.reset with | .None => true | .Owed .. => false) := by
      cases hr : row.reset <;> rw [hr] at hrst <;>
        exact ⟨(Prod.mk.inj (ok_inj hrst)).1.symm, (Prod.mk.inj (ok_inj hrst)).2.symm⟩
    cases b1_rst with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      simp only [TcpEffect.Tcp.offer_reset_eq] at h
      obtain ⟨sl, _, h⟩ := bind_ok_inv h
      by_cases hfull : s.owed_len >= Slice.len sl
      · -- The owed ring is full: `offer_reset` hands back the state it was given, so the
        -- row at `at_` is the read row with its own reset, and its cold mask is the read one.
        simp only [hfull, ↓reduceIte] at h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        obtain ⟨_, hreadR⟩ := hRows.2.1 s.rows at_ row back0 hmut { row with reset := r_rst }
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
          (back0 (some { row with reset := r_rst })) at_ = ok (some row') at hrow'
        rw [hreadR at_] at hrow'; simp at hrow'; subst hrow'; exact hdef
      exfalso
      simp only [hfull, ↓reduceIte] at h
      obtain ⟨⟨_, s_st⟩, hst, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hst_rows : s_st.rows = back0 (some { row with reset := r_rst }) := by
        rw [TcpLayerStepClock.step_clock_clockAt] at hst; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hst)
        unfold stepped; split <;> rfl
      obtain ⟨o_r, _, hrow_r, hmut_r⟩ := hRows.1 s_st.rows at_
      rw [hmut_r, bind_ok] at h; simp only [uncurry_apply_pair] at h
      have hor_eq : o_r = some { row with reset := r_rst } := by
        obtain ⟨_, hread_r⟩ := hRows.2.1 s.rows at_ row back0 hmut { row with reset := r_rst }
        rw [hst_rows, hread_r at_] at hrow_r; simp at hrow_r; exact hrow_r.symm
      rw [hor_eq] at h
      cases hr : row.reset with
      | None => rw [hr] at hrst_eq; cases hrst_eq.2
      | Owed ends sq tos hop ts_p ts_v ts_e =>
        have hr_r : r_rst = conn.Reset.Owed ends sq tos hop ts_p ts_v ts_e := hrst_eq.1.trans hr
        simp only [hr_r] at h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨o1, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        cases (Prod.mk.inj (ok_inj h)).1
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨_, eff⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨⟨res, row3, b5⟩, hplan, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have source : ({ row with reset := r_rst } : conn.Conn Bf Rn) = row := by rw [hrst_eq.1]
      rw [source] at hplan
      have firstTick := plan_row_ticks_eq mem row row3 s.key s.built b5 eff res hplan time
      obtain ⟨⟨finalBuilt, row4, flags⟩, replanned, h⟩ := bind_ok_inv h
      change (if res = PLAN_AGAIN then do
        let (code, next, built) ←
          plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row3 s.key s.micros b5 eff
        ok (built, next, code)
      else ok (b5, row3, res)) = ok (finalBuilt, row4, flags) at replanned
      simp only [uncurry_apply_pair] at h
      have finalTick : TcpEffect.TickRuns row4 time ↔ TcpEffect.TickRuns row time := by
        split at replanned
        · obtain ⟨⟨_, _, _⟩, second, replanned⟩ := bind_ok_inv replanned
          simp only [uncurry_apply_pair] at replanned
          have ⟨builtEq, pairEq⟩ := Prod.mk.inj (ok_inj replanned)
          have ⟨rowEq, flagsEq⟩ := Prod.mk.inj pairEq
          rw [builtEq, rowEq, flagsEq] at second
          exact (plan_row_ticks_eq mem row3 row4 s.key b5 finalBuilt eff flags second time).trans firstTick
        · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj replanned)
          exact firstTick
      split at h
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        obtain ⟨_, hread4⟩ := hRows.2.1 s.rows at_ row back0 hmut row4
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row4)) at_ = _ at hrow'
        rw [hread4 at_] at hrow'; simp at hrow'; subst hrow'
        rw [finalTick]; exact hdef
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        cases (Prod.mk.inj (ok_inj h)).1
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
    obtain ⟨_, hread1⟩ := hRows.2.1 s.rows at_ row back0 hmut row
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) at_ = ok (some row') at hrow'
    rw [hread1 at_] at hrow'; simp at hrow'; subst hrow'; exact hdef

/-- `Tcp.offer_after_tick` on a row it does not tick leaves the row as it was, so its plan step is
`offerTail` on that row, which leaves no tick due. -/
theorem offer_after_tick_none_preserves_deferred
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s0 s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now eff : U64) (row row' : conn.Conn Bf Rn)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows at_ = ok (some row))
    (hrow' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row'))
    (hleft : ¬ TcpEffect.TickRuns row eff)
    (h : Tcp.offer_after_tick mem s0 at_ (TcpLayerStepClock.clockAt now) eff = ok (none, s1)) :
    ¬ TcpEffect.TickRuns row' eff := by
  obtain ⟨o, back, read, opened⟩ := hRows.1 s0.rows at_
  rw [hrow] at read
  obtain rfl := ok_inj read
  obtain ⟨_, rowRead⟩ := hRows.2.1 s0.rows at_ row back opened row
  obtain ⟨o', back', read', opened'⟩ := hRows.1 (back (some row)) at_
  rw [rowRead at_] at read'
  simp at read'
  subst o'
  rw [TcpLayerTopTimersProgress.offer_after_tick_of_deferred_row mem opened hleft opened'] at h
  exact offerTail_none_preserves_deferred mem hRows
    { s0 with rows := back (some row), clock := eff } s1 at_ now row row' back'
    opened' hrow' hleft h

end QuietHost
end TcpLayerTopTimersQuiet
