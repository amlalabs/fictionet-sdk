import RttProofs
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.RetransAllowed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Rows.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Burst.Rows.TickBodyBurstLe
import TcpLayer.Lemmas.Timers.Burst.Rows.TimedOutTick
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.Output.ResumeWait
import TcpLayer.Effect.Tcp.SeatSynIss
import TcpLayer.Effect.Tcp.TickIfNotDeferred
import TcpLayer.Effect.User.SynUnsent
import TcpLayer.Lemmas.User.SeatIssShape
import TcpLayer.Effect.Output.RestartAfterIdle
import TcpLayer.Effect.Output.Tick
import TcpLayer.Effect.Output.Probing
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.SegmentOrNothing

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstRows

/-- Planning keeps the flight store. Its only change to the send origin is
seating an initial SYN, when neither row has sent sequence space. -/
structure PlanRowFlightFrame {B E : Type} (before after : conn.Conn B E) : Prop where
  flight : after.flight = before.flight
  sendOrigin : (after.send = before.send ∧ after.send_buffer = before.send_buffer) ∨
    (before.send.max = before.send.iss ∧ after.send.max = after.send.iss)

theorem PlanRowFlightFrame.refl {B E : Type} (row : conn.Conn B E) : PlanRowFlightFrame row row :=
  ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem PlanRowFlightFrame.trans {B E : Type} {before mid after : conn.Conn B E}
    (first : PlanRowFlightFrame before mid) (second : PlanRowFlightFrame mid after) :
    PlanRowFlightFrame before after := by
  refine ⟨second.flight.trans first.flight, ?_⟩
  rcases first.sendOrigin with ⟨send1, buffer1⟩ | ⟨initial, midInitial⟩ <;>
    rcases second.sendOrigin with ⟨send2, buffer2⟩ | ⟨midInitial, afterInitial⟩
  · exact Or.inl ⟨send2.trans send1, buffer2.trans buffer1⟩
  · exact Or.inr ⟨by rw [send1] at midInitial; exact midInitial, afterInitial⟩
  · exact Or.inr ⟨initial, by rw [send2]; exact midInitial⟩
  · exact Or.inr ⟨initial, afterInitial⟩

theorem PlanRowFlightFrame.wf {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {before after : conn.Conn B E}
    (frame : PlanRowFlightFrame before after) (prior : RowFlightWf law before)
    (initial : before.send.max = before.send.iss →
      before.flight.len.val = 0 ∧ before.flight.retry_end.val = 0) :
    RowFlightWf law after := by
  rcases frame.sendOrigin with ⟨send, buffer⟩ | ⟨wasInitial, _⟩
  · exact RowFlightWf.of_frame prior frame.flight
      (congrArg conn.Sending.iss send) (congrArg conn.Sending.una send)
      (congrArg conn.Sending.max send) (congrArg ring.Ring.len buffer)
  · obtain ⟨empty, noRetry⟩ := initial wasInitial
    unfold RowFlightWf
    rw [frame.flight]
    exact FlightWf.of_empty prior.cap empty (prior.empty_tail empty) noRetry prior.fin_storage _ _ _ _

theorem PlanRowFlightFrame.preserves_planning_flight {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {before after : conn.Conn B E}
    (frame : PlanRowFlightFrame before after) (prior : PlanningFlightWf law before) :
    PlanningFlightWf law after := by
  refine ⟨frame.wf prior.bounds prior.beforeSyn, ?_⟩
  rcases frame.sendOrigin with ⟨send, _⟩ | ⟨initial, _⟩
  · exact EmptyFlightBeforeSyn.of_frame prior.beforeSyn
      (congrArg conn.Sending.max send) (congrArg conn.Sending.iss send)
      (congrArg flight.Flight.len frame.flight) (by rw [frame.flight])
  · intro _
    rw [frame.flight]
    exact prior.beforeSyn initial

/-- `plan` holds only in a state with a four-tuple: SYN-RECEIVED or an opened one. -/
theorem plan_held_four_tuple {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (held : output.Conn.plan iR iM eR eM row = ok output.Planned.Held) :
    HasFourTuple row.incarnation.state := by
  cases (TcpEffect.plan_effect iR iM eR eM row _).mp held with
  | ack _ _ run => exact absurd run TcpEffect.segment_or_nothing_not_held
  | syn _ _ run => exact absurd run TcpEffect.segment_or_nothing_not_held
  | synReceived state _ => rw [state]; trivial
  | opened state _ =>
    unfold TcpEffect.Opened at state
    rcases state with h | h | h | h | h | h <;> rw [h] <;> trivial

theorem plan_row_burst_and_mss {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (key : Std.Array U8 32#usize) {micros : Std.U64}
    (row row' : conn.Conn B E) (built built' : output.Built) (res : U8)
    (unsent : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived →
      row.incarnation.send.max = row.incarnation.send.iss →
      row.incarnation.send.next.val ≤ row.incarnation.send.una.val)
    (floor : HasFourTuple row.incarnation.state → 1000 ≤ row.incarnation.rtt.rto.val)
    (h : plan_row iR iM eR eM row key micros built now = ok (res, row', built')) :
    rowBurstLe now row row' ∧ rowMssBudget row' = rowMssBudget row ∧
    PlanRowFlightFrame row row' := by
  simp only [TcpEffect.plan_row_eq] at h
  obtain ⟨clock, readClock, h⟩ := bind_ok_inv h
  obtain ⟨bsyn, hbsyn, h⟩ := bind_ok_inv h
  obtain ⟨row1, hrow1, h⟩ := bind_ok_inv h
  have h1 : rowBurstLe now row row1 ∧ rowMssBudget row1 = rowMssBudget row ∧
      PlanRowFlightFrame row row1 ∧ row1.incarnation.state = row.incarnation.state ∧
      row1.incarnation.rtt = row.incarnation.rtt := by
    cases bsyn with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrow1
      obtain rfl := ok_inj hrow1
      exact ⟨rowBurstLe_refl now row, rfl, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, rfl, rfl⟩
    | true =>
      simp only [↓reduceIte] at hrow1
      rw [TcpEffect.syn_unsent_eq] at hbsyn
      obtain ⟨hi, hst, hm⟩ := (TcpEffect.synUnsent_true _).mp (Result.ok_injective hbsyn)
      have hsyn1 : synUnsentBit row = 1 := by
        change row.incarnation.isn = _ at hi
        change row.incarnation.state = _ ∨ row.incarnation.state = _ at hst
        change row.incarnation.send.max = _ at hm
        unfold synUnsentBit
        rcases hst with hst | hst <;> simp [hi, hst, hm]
      simp only [TcpEffect.seat_syn_iss_eq] at hrow1
      obtain ⟨_, _, hrow1⟩ := bind_ok_inv hrow1
      obtain ⟨iss1, _, hrow1⟩ := bind_ok_inv hrow1
      obtain ⟨_, hrow1, stamp⟩ := bind_ok_inv hrow1
      obtain ⟨start, _, -, rfl, -⟩ := ((TcpEffect.seat_iss_effect _ _ _ _ _ _ _).mp hrow1).shape
      have hseat_f : row1.incarnation.state = row.incarnation.state ∧ row1.reopen = row.reopen ∧
          row1.incarnation.tw_at_far = row.incarnation.tw_at_far ∧
          row1.incarnation.probe_answered = row.incarnation.probe_answered ∧ row1.incarnation.cold_mask = row.incarnation.cold_mask ∧
          row1.incarnation.timers = row.incarnation.timers ∧ row1.reset = row.reset ∧
          row1.incarnation.isn = conn.Isn.Seated ∧ rowMssBudget row1 = rowMssBudget row ∧
          PlanRowFlightFrame row row1 ∧ row1.incarnation.rtt = row.incarnation.rtt ∧
          probeWork now row1 = 0 := by
        rw [← ok_inj stamp]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, Or.inr ⟨hm, rfl⟩⟩, rfl,
          probeWork_of_not_probing (TcpEffect.probing_of_una_le_iss le_rfl)⟩
      obtain ⟨state, reopen, far, probe, cold, timers, reset, seated, mss, flight, rtt, quiet⟩ := hseat_f
      have hpa_eq : probeAnsBit row1 = probeAnsBit row := by
        unfold probeAnsBit
        rw [reopen, probe]
      have htc_le : tickingCount now row1 ≤ tickingCount now row := by
        have live := liveCount_mono (row := row) (row' := row1)
          (r := timerReached row.incarnation.timers.retransmit now) (b := 1) state
          (fun sent => absurd sent (Nat.not_lt.mpr (unsent hst hm))) (le_refl _) (le_refl _)
        unfold tickingCount
        rw [cold, state, far, timers, quiet]
        split <;> omega
      have hrst_eq : resetBit row1 = resetBit row := by
        unfold resetBit
        rw [reset]
      have hsyn2 : synUnsentBit row1 = 0 := by
        unfold synUnsentBit
        simp [seated]
      refine ⟨Or.inr ⟨hpa_eq, (Nat.lt_or_eq_of_le htc_le).imp id fun htc_eq => ⟨htc_eq, Or.inr ⟨hrst_eq,
        Nat.le_of_lt (rowSendProgress_lt_of_syn_drop row _ (by rw [hsyn1, hsyn2]; exact Nat.zero_lt_one))⟩⟩⟩, mss, flight, state, rtt⟩
  obtain ⟨h1_le, h1_mss, h1_flight, state1, rtt1⟩ := h1
  obtain ⟨waited, waitRun, h⟩ := bind_ok_inv h
  have waits (since : U64) (shut : row1.incarnation.send.window = 0#u64 → since = row1.incarnation.retrans.una_since) :
      rowBurstLe now row1 (TcpEffect.waitedFrom row1 since) := by
    unfold TcpEffect.waitedFrom
    rcases TcpEffect.waitTimersFrom_cases row1 since with same | ⟨-, unprobed, -, -, -, -, moved⟩
    · rw [same]; exact rowBurstLe_refl now row1
    · rw [moved]
      refine rowBurstLe_of_persist row1.owes fun probes => ?_
      have window := (TcpEffect.probing_iff.mp probes).1
      rw [TcpEffect.persistFrom_shut window, shut window, ← TcpEffect.probeAt_of_unprobed unprobed]
      exact le_max_left _ _
  have h1_le : rowBurstLe now row waited := rowBurstLe_trans h1_le (by
    cases (TcpEffect.resume_wait_effect iR iM eR eM row1 waited).mp waitRun with
    | closed => exact waits _ fun _ => rfl
    | held => exact waits _ fun shut => ite_eq_left shut
    | nothing | fits => exact rowBurstLe_refl now _)
  have ⟨h1_mss, h1_flight, state1, rtt1⟩ : rowMssBudget waited = rowMssBudget row ∧ PlanRowFlightFrame row waited ∧
      waited.incarnation.state = row.incarnation.state ∧ waited.incarnation.rtt = row.incarnation.rtt := by
    obtain ⟨_, _, rfl⟩ := TcpEffect.resume_wait_shape waitRun
    exact ⟨h1_mss, h1_flight.trans ⟨rfl, .inl ⟨rfl, rfl⟩⟩, state1, rtt1⟩
  obtain ⟨pl, planRun, h⟩ := bind_ok_inv h
  cases pl with
  | Segment p =>
    dsimp only at h
    by_cases hasText : p.text > 0#u64
    case' neg =>
      rw [ite_eq_right hasText] at h
      let planned := waited
      have planned_eq : planned = waited := rfl
      rw [← planned_eq] at h
    case' pos =>
      rw [ite_eq_left hasText] at h
      obtain ⟨idle, -, h⟩ := bind_ok_inv h
      obtain ⟨rto, -, h⟩ := bind_ok_inv h
      by_cases idleDue : idle > rto
      case' neg =>
        rw [ite_eq_right idleDue] at h
        let planned := waited
        have planned_eq : planned = waited := rfl
        rw [← planned_eq] at h
      case' pos =>
        rw [ite_eq_left idleDue] at h
        obtain ⟨⟨again, planned⟩, restartRun, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        have restartFrame : rowBurstLe now waited planned ∧ rowMssBudget planned = rowMssBudget waited ∧
            PlanRowFlightFrame waited planned := by
          obtain ⟨_, _, _, rfl⟩ := TcpEffect.restart_after_idle_shape iR iM eR eM restartRun
          exact ⟨rowBurstLe_refl now waited, rfl, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
        obtain ⟨restartRank, restartMss, restartFlight⟩ := restartFrame
        have h1_le := rowBurstLe_trans h1_le restartRank
        have h1_mss := restartMss.trans h1_mss
        have h1_flight := h1_flight.trans restartFlight
        by_cases retry : again = true
        case' neg =>
          rw [ite_eq_right retry] at h
        case' pos =>
          rw [ite_eq_left retry] at h
          obtain ⟨-, rfl, -⟩ := Prod.mk.inj (ok_inj h)
          exact ⟨h1_le, h1_mss, h1_flight.trans ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    all_goals
      by_cases hret : p.seq < planned.incarnation.send.max
      · simp only [hret, ↓reduceIte, lift, bind_ok, TcpEffect.probing_eq] at h
        by_cases htxt : ((decide (p.text > 0#u64) || ((p.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8) ||
            TcpEffect.probing planned) = true)
        · simp only [htxt, ↓reduceIte] at h
          obtain ⟨allow, _, h⟩ := bind_ok_inv h
          cases allow with
          | true =>
            simp only [↓reduceIte] at h
            obtain ⟨o, _, h⟩ := bind_ok_inv h
            cases o with
            | none =>
              rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
              rcases Prod.mk.inj hr with ⟨rfl, _⟩
              exact ⟨h1_le, h1_mss, h1_flight.trans ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
            | some b1 =>
              simp only [lift, bind_ok] at h
              rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
              rcases Prod.mk.inj hr with ⟨rfl, _⟩
              exact ⟨h1_le, h1_mss, h1_flight.trans ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨reached, _, h⟩ := bind_ok_inv h
            obtain ⟨timers, settled, h⟩ := bind_ok_inv h
            have timerFields := denied_persist_timers planned.incarnation.timers timers reached settled
            have tailLe (owes : Bool) : rowBurstLe now planned
                { planned with owes := owes, incarnation.timers := timers } := by
              rcases timerFields with rfl | ⟨_, rfl⟩
              · exact rowBurstLe_refl now planned
              · exact rowBurstLe_of_persist owes fun _ => (timerReached_far now).trans_le (Nat.zero_le _)
            obtain ⟨ack, _, h⟩ := bind_ok_inv h
            cases ack with
            | none =>
              rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
              rcases Prod.mk.inj hr with ⟨rfl, _⟩
              exact ⟨rowBurstLe_trans h1_le (tailLe false), h1_mss, h1_flight.trans ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
            | some plan =>
              obtain ⟨output, _, h⟩ := bind_ok_inv h
              cases output <;> simp only [lift, bind_ok] at h <;>
                rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩ <;>
                rcases Prod.mk.inj hr with ⟨rfl, _⟩ <;>
                exact ⟨rowBurstLe_trans h1_le (tailLe planned.owes), h1_mss, h1_flight.trans ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
        · simp only [htxt, ↓reduceIte] at h
          obtain ⟨o, _, h⟩ := bind_ok_inv h
          cases o with
          | none =>
            rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
            rcases Prod.mk.inj hr with ⟨rfl, _⟩
            exact ⟨h1_le, h1_mss, h1_flight.trans ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
          | some b1 =>
            simp only [lift, bind_ok] at h
            rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
            rcases Prod.mk.inj hr with ⟨rfl, _⟩
            exact ⟨h1_le, h1_mss, h1_flight.trans ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
      · simp only [hret, ↓reduceIte] at h
        obtain ⟨o, _, h⟩ := bind_ok_inv h
        cases o with
        | none =>
          rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
          rcases Prod.mk.inj hr with ⟨rfl, _⟩
          exact ⟨h1_le, h1_mss, h1_flight.trans ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
        | some b1 =>
          simp only [lift, bind_ok] at h
          rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
          rcases Prod.mk.inj hr with ⟨rfl, _⟩
          exact ⟨h1_le, h1_mss, h1_flight.trans ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
  | Held =>
    obtain ⟨planned, hhold, h⟩ := bind_ok_inv h
    rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
    rcases Prod.mk.inj hr with ⟨rfl, _⟩
    have live := plan_held_four_tuple iR iM eR eM waited planRun
    obtain ⟨_, _, rfl, sooner⟩ := hold_persist iR iM eR eM (row := { waited with owes := false })
      (rtt1 ▸ floor (state1 ▸ live)) hhold
    exact ⟨rowBurstLe_trans h1_le (rowBurstLe_of_persist false fun _ => sooner.trans (le_max_right _ _)), h1_mss,
      h1_flight.trans ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
  | Nothing =>
    rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
    rcases Prod.mk.inj hr with ⟨rfl, _⟩
    exact ⟨h1_le, h1_mss, h1_flight.trans ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩

theorem arm_idle_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E)
    (h : alive.Conn.arm_idle iR iM eR eM row = ok row') :
    ArmIdleFields row row' := by
  rw [TcpEffect.arm_idle_eq] at h
  obtain rfl := ok_inj h
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    TcpLayerTopTimersTickRow.keepAliveAt_val_eq row, TcpLayerTopTimersTickRow.userTimeoutAt_val_eq row,
    ?_, rfl, rfl⟩
  intro hiss
  dsimp only [TcpEffect.armed, TcpEffect.idleAt]
  rw [TcpEffect.lesser_val, TcpLayerTopTimersTickRow.keepAliveAt_val_eq row,
    TcpLayerTopTimersTickRow.userTimeoutAt_val_eq row hiss]


/-- `tick_if_not_deferred` leaves a row it does not tick, and reports nothing. -/
theorem tick_if_not_deferred_deferred {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E) (res : Bool × Bool)
    (left : ¬ TcpEffect.TickRuns row now)
    (h : tick_if_not_deferred iR iM eR eM row now = ok (res, row')) :
    res = (false, false) ∧ row' = row := by
  rw [TcpEffect.tick_if_not_deferred_eq, ite_eq_right left] at h
  obtain ⟨hres, hrow⟩ := Prod.mk.inj (ok_inj h)
  exact ⟨hres.symm, hrow.symm⟩

/-- `tick_if_not_deferred` on a row it ticks is `output.Conn.tick` on that row,
with the ticked row's report and advice flags. -/
theorem tick_if_not_deferred_ticked {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E) (res : Bool × Bool)
    (runs : TcpEffect.TickRuns row now)
    (h : tick_if_not_deferred iR iM eR eM row now = ok (res, row')) :
    output.Conn.tick iR iM eR eM row now = ok row' ∧
      res = (row'.reports.pending, row'.incarnation.retrans.negative_advice_owed) := by
  rw [TcpEffect.tick_if_not_deferred_eq, ite_eq_left runs] at h
  obtain ⟨row1, htick, h⟩ := bind_ok_inv h
  obtain ⟨hres, hrow⟩ := Prod.mk.inj (ok_inj h)
  subst hrow
  exact ⟨htick, hres.symm⟩

/-- A tick of a marked row at its user timeout closes it, or only moves its clock. -/
theorem tick_if_not_deferred_timed_out {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E) (res : Bool × Bool)
    (marked : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (runs : TcpEffect.TickRuns row now)
    (unanswered : row.incarnation.user_timeout_at.val < seq.FAR.val → ¬ TcpEffect.ProbeAnswered row)
    (h : tick_if_not_deferred iR iM eR eM row now = ok (res, row')) :
    row' = TcpEffect.tickClocked row now ∨
      (probeAnsBit row' ≤ probeAnsBit row ∧
        (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
        row'.incarnation.state = conn.State.Closed ∧
        row'.incarnation.timers = conn.Timers.NONE) :=
  have reached := runs.resolve_left marked
  tick_timed_out iR iM eR eM now row row' reached (unanswered reached.2)
    (tick_if_not_deferred_ticked iR iM eR eM now row row' res runs h).1

theorem tick_if_not_deferred_burst_le {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E) (res : Bool × Bool)
    (hft : HasFourTuple row.incarnation.state)
    (hka_le : row.incarnation.keep_alive_from.val ≤ now.val)
    (hidle : IdleDeadlineOk row)
    (unanswered : row.incarnation.user_timeout_at.val < seq.FAR.val → ¬ TcpEffect.ProbeAnswered row)
    (hcfg : (RttProofs.config row.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (hmin : 1000 ≤ row.incarnation.rtt_config.minimum.val)
    (hcap : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap)
    (floor : 1000 ≤ row.rtt.rto.val)
    (ordered : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (h : tick_if_not_deferred iR iM eR eM row now = ok (res, row')) :
    rowBurstLe now row row' := by
  by_cases hnodef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
  · exact (tick_body_burst_le iR iM eR eM hnodef hft hka_le hidle hcfg hbnd hmin hcap floor ordered
      ((TcpEffect.tick_effect iR iM eR eM row now row').mp
        (tick_if_not_deferred_ticked iR iM eR eM now row row' res (Or.inl hnodef) h).1)).2
  by_cases runs : TcpEffect.TickRuns row now
  · rcases tick_if_not_deferred_timed_out iR iM eR eM now row row' res hnodef runs unanswered h with
      rfl | ⟨probe, clear, state, timers⟩
    · exact rowBurstLe_refl now row
    · -- The marked row counted its reached idle timer; the closed row counts nothing.
      have reached := runs.resolve_left hnodef
      have before : 1 ≤ tickingCount now row := by
        have idle := hidle.1
        unfold tickingCount
        rw [ite_eq_left hnodef]
        exact (ite_eq_left (c := _ ∧ _) ⟨by omega, by omega⟩).ge.trans (Nat.le_add_right _ _)
      have after : tickingCount now row' = 0 := by
        unfold tickingCount
        rw [ite_eq_right (not_not_intro clear), state, timers, conn.Timers.NONE_eq]
        simp only [timerReached_far, liveCount_closed _ _ state,
          probeWork_of_no_tuple (by rw [state]; exact id : ¬ HasFourTuple row'.incarnation.state)]
      rcases Nat.lt_or_eq_of_le probe with lower | same
      · exact Or.inl lower
      · exact Or.inr ⟨same, Or.inl (by omega)⟩
  · obtain ⟨_, rfl⟩ := tick_if_not_deferred_deferred iR iM eR eM now row row' res runs h
    exact rowBurstLe_refl now _

#print axioms tick_if_not_deferred_burst_le

end TcpLayerTopTimersBurstRows
