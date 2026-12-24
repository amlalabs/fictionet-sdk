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
import TcpLayer.Effect.Tcp.SeatSynIss
import TcpLayer.Effect.Tcp.TickIfNotDeferred
import TcpLayer.Effect.User.SynUnsent
import TcpLayer.Lemmas.User.SeatIssShape
import TcpLayer.Effect.Output.RestartAfterIdle
import TcpLayer.Effect.Output.Tick

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstRows

/-! ## 1. `retransmission_allowed` preserves `rowBurstLe` unconditionally -/

theorem retransmission_allowed_burst_le {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (clk now : U64) (row row' : conn.Conn B E) (flags : U8) (b : Bool)
    (h : arrive.Conn.retransmission_allowed iR iM eR eM row flags now = ok (b, row')) :
    rowBurstLe clk row row' := by
  obtain ⟨allow, row1, hspec, hfalse, htrue⟩ :=
    TcpLayerRetransAllowed.retransmission_allowed_spec iR iM eR eM row flags now
  rw [hspec] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
  cases allow with
  | false =>
    obtain ⟨_, hr1⟩ := hfalse rfl
    rw [hr1]
    refine Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩⟩
    unfold rowSendProgress resendRank
    have hs : synUnsentBit { row with incarnation.resend := conn.Resend.No } = synUnsentBit row := rfl
    rw [hs]
    cases hr : row.incarnation.resend <;> simp only [hr] <;> omega
  | true =>
    rw [(htrue rfl).1]
    exact rowBurstLe_refl clk row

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

theorem plan_row_burst_and_mss {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (clk now : U64) (key : Std.Array U8 32#usize)
    (row row' : conn.Conn B E) (built built' : output.Built) (res : U8)
    (unsent : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived →
      row.incarnation.send.max = row.incarnation.send.iss →
      row.incarnation.send.next.val ≤ row.incarnation.send.una.val)
    (h : plan_row iR iM eR eM row key built now = ok (res, row', built')) :
    rowBurstLe clk row row' ∧ rowMssBudget row' = rowMssBudget row ∧
    PlanRowFlightFrame row row' := by
  simp only [TcpEffect.plan_row_eq] at h
  obtain ⟨clock, readClock, h⟩ := bind_ok_inv h
  obtain ⟨bsyn, hbsyn, h⟩ := bind_ok_inv h
  obtain ⟨row1, hrow1, h⟩ := bind_ok_inv h
  have h1 : rowBurstLe clk row row1 ∧ rowMssBudget row1 = rowMssBudget row ∧
      PlanRowFlightFrame row row1 := by
    cases bsyn with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrow1
      obtain rfl := ok_inj hrow1
      exact ⟨rowBurstLe_refl clk row, rfl, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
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
          PlanRowFlightFrame row row1 := by
        rw [← ok_inj stamp]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, Or.inr ⟨hm, rfl⟩⟩⟩
      obtain ⟨state, reopen, far, probe, cold, timers, reset, seated, mss, flight⟩ := hseat_f
      have hpa_eq : probeAnsBit row1 = probeAnsBit row := by
        unfold probeAnsBit
        rw [reopen, probe]
      have htc_le : tickingCount clk row1 ≤ tickingCount clk row := by
        have live := liveCount_mono (row := row) (row' := row1)
          (r := timerReached row.incarnation.timers.retransmit clk) (b := 1) state
          (fun sent => absurd sent (Nat.not_lt.mpr (unsent hst hm))) (le_refl _) (le_refl _)
        unfold tickingCount
        rw [cold, state, far, timers]
        split
        · exact le_refl _
        · exact Nat.add_le_add_left live _
      have hrst_eq : resetBit row1 = resetBit row := by
        unfold resetBit
        rw [reset]
      have hsyn2 : synUnsentBit row1 = 0 := by
        unfold synUnsentBit
        simp [seated]
      refine ⟨Or.inr ⟨hpa_eq, (Nat.lt_or_eq_of_le htc_le).imp id fun htc_eq => ⟨htc_eq, Or.inr ⟨hrst_eq,
        Nat.le_of_lt (rowSendProgress_lt_of_syn_drop row _ (by rw [hsyn1, hsyn2]; exact Nat.zero_lt_one))⟩⟩⟩, mss, flight⟩
  obtain ⟨h1_le, h1_mss, h1_flight⟩ := h1
  obtain ⟨pl, _, h⟩ := bind_ok_inv h
  cases pl with
  | Segment p =>
    dsimp only at h
    by_cases hasText : p.text > 0#u64
    case' neg =>
      rw [ite_eq_right hasText] at h
      let planned := row1
      have planned_eq : planned = row1 := rfl
      rw [← planned_eq] at h
    case' pos =>
      rw [ite_eq_left hasText] at h
      obtain ⟨idle, -, h⟩ := bind_ok_inv h
      obtain ⟨rto, -, h⟩ := bind_ok_inv h
      by_cases idleDue : idle > rto
      case' neg =>
        rw [ite_eq_right idleDue] at h
        let planned := row1
        have planned_eq : planned = row1 := rfl
        rw [← planned_eq] at h
      case' pos =>
        rw [ite_eq_left idleDue] at h
        obtain ⟨⟨again, planned⟩, restartRun, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        have restartFrame : rowBurstLe clk row1 planned ∧ rowMssBudget planned = rowMssBudget row1 ∧
            PlanRowFlightFrame row1 planned := by
          obtain ⟨_, _, _, rfl⟩ := TcpEffect.restart_after_idle_shape iR iM eR eM restartRun
          exact ⟨rowBurstLe_refl clk row1, rfl, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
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
      · simp only [hret, ↓reduceIte, lift, bind_ok] at h
        by_cases htxt : ((decide (p.text > 0#u64) || ((p.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true)
        · simp only [htxt, ↓reduceIte] at h
          obtain ⟨⟨allow, row2⟩, hchk, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          have h2_le : rowBurstLe clk row row2 :=
            rowBurstLe_trans h1_le
              (retransmission_allowed_burst_le iR iM eR eM clk now planned row2 p.flags allow hchk)
          have h2_frame : rowMssBudget row2 = rowMssBudget row ∧ PlanRowFlightFrame row row2 := by
            obtain ⟨_, _, result, denied, allowed⟩ :=
              TcpLayerRetransAllowed.retransmission_allowed_spec iR iM eR eM planned p.flags now
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hchk.symm.trans result))
            cases allow
            · rw [(denied rfl).2]
              exact ⟨h1_mss, h1_flight.trans ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
            · rw [(allowed rfl).1]
              exact ⟨h1_mss, h1_flight.trans ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
          obtain ⟨h2_mss, h2_flight⟩ := h2_frame
          cases allow with
          | true =>
            simp only [↓reduceIte] at h
            obtain ⟨o, _, h⟩ := bind_ok_inv h
            cases o with
            | none =>
              rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
              rcases Prod.mk.inj hr with ⟨rfl, _⟩
              exact ⟨h2_le, h2_mss, h2_flight.trans ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
            | some b1 =>
              simp only [lift, bind_ok] at h
              rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
              rcases Prod.mk.inj hr with ⟨rfl, _⟩
              exact ⟨h2_le, h2_mss, h2_flight.trans ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨reached, _, h⟩ := bind_ok_inv h
            obtain ⟨timers, settled, h⟩ := bind_ok_inv h
            have timerFields := denied_persist_timers row2.incarnation.timers timers reached settled
            have tailLe (owes : Bool) : rowBurstLe clk row2
                { row2 with owes := owes, incarnation.timers := timers } := by
              rcases timerFields with rfl | ⟨_, rfl⟩ <;> exact rowBurstLe_refl clk row2
            obtain ⟨ack, _, h⟩ := bind_ok_inv h
            cases ack with
            | none =>
              rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
              rcases Prod.mk.inj hr with ⟨rfl, _⟩
              exact ⟨rowBurstLe_trans h2_le (tailLe false), h2_mss, h2_flight.trans ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
            | some plan =>
              obtain ⟨output, _, h⟩ := bind_ok_inv h
              cases output <;> simp only [lift, bind_ok] at h <;>
                rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩ <;>
                rcases Prod.mk.inj hr with ⟨rfl, _⟩ <;>
                exact ⟨rowBurstLe_trans h2_le (tailLe row2.owes), h2_mss, h2_flight.trans ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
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
    obtain ⟨row2, hhold, h⟩ := bind_ok_inv h
    rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
    rcases Prod.mk.inj hr with ⟨rfl, _⟩
    obtain ⟨e4, e3, e2, e1, mss, flight, send, buffer⟩ := hold_burst_eq iR iM eR eM clk now { row1 with owes := false } row2 hhold
    exact ⟨rowBurstLe_trans h1_le (Or.inr ⟨e4, Or.inr ⟨e3, Or.inr ⟨e2, le_of_eq e1⟩⟩⟩),
      mss.trans h1_mss, h1_flight.trans ⟨flight, Or.inl ⟨send, buffer⟩⟩⟩
  | Nothing =>
    rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
    rcases Prod.mk.inj hr with ⟨rfl, _⟩
    exact ⟨h1_le, h1_mss, h1_flight.trans ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩

theorem plan_row_burst_le {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (clk now : U64) (key : Std.Array U8 32#usize)
    (row row' : conn.Conn B E) (built built' : output.Built) (res : U8)
    (unsent : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived →
      row.incarnation.send.max = row.incarnation.send.iss →
      row.incarnation.send.next.val ≤ row.incarnation.send.una.val)
    (h : plan_row iR iM eR eM row key built now = ok (res, row', built')) :
    rowBurstLe clk row row' :=
  (plan_row_burst_and_mss iR iM eR eM clk now key row row' built built' res unsent h).1

theorem arm_idle_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E)
    (h : alive.Conn.arm_idle iR iM eR eM row = ok row') :
    ArmIdleFields row row' := by
  obtain ⟨state, cold, reopen, probe, reset, isn, send, resend, sendCold, keepAlive, ack,
    tw, retry, ackDeadline, keepAliveDeadline, userDeadline, idleDeadline, rtt, config⟩ :=
    arm_idle_spec_with_far iR iM eR eM row row' h
  exact ⟨state, cold, reopen.1, probe, reset, isn, send, resend, sendCold, keepAlive, ack,
    tw, retry, ackDeadline, keepAliveDeadline, userDeadline, idleDeadline, rtt, config⟩

theorem tick_burst_le {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E)
    (hnodef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hka_le : row.incarnation.keep_alive_from.val ≤ now.val)
    (hidle : IdleDeadlineOk row)
    (hcfg : (RttProofs.config row.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (hmin : 1000 ≤ row.incarnation.rtt_config.minimum.val)
    (hcap : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap)
    (h : output.Conn.tick iR iM eR eM row now = ok row') :
    rowBurstLe now row row' :=
  tick_body_burst_le iR iM eR eM now row row' hnodef hka_le hidle hcfg hbnd hmin hcap
    ((TcpEffect.tick_effect iR iM eR eM row now row').mp h)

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
    (hka_le : row.incarnation.keep_alive_from.val ≤ now.val)
    (hidle : IdleDeadlineOk row)
    (unanswered : row.incarnation.user_timeout_at.val < seq.FAR.val → ¬ TcpEffect.ProbeAnswered row)
    (hcfg : (RttProofs.config row.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (hmin : 1000 ≤ row.incarnation.rtt_config.minimum.val)
    (hcap : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap)
    (h : tick_if_not_deferred iR iM eR eM row now = ok (res, row')) :
    rowBurstLe now row row' := by
  by_cases hnodef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
  · exact tick_burst_le iR iM eR eM now row row' hnodef hka_le hidle hcfg hbnd hmin hcap
      (tick_if_not_deferred_ticked iR iM eR eM now row row' res (Or.inl hnodef) h).1
  by_cases runs : TcpEffect.TickRuns row now
  · rcases tick_if_not_deferred_timed_out iR iM eR eM now row row' res hnodef runs unanswered h with
      rfl | ⟨probe, clear, state, timers⟩
    · exact rowBurstLe_refl now row
    · -- The marked row counted its reached idle timer; the closed row counts nothing.
      have reached := runs.resolve_left hnodef
      have before : tickingCount now row = 1 := by
        have idle := hidle.1
        unfold tickingCount
        rw [ite_eq_left hnodef]
        exact ite_eq_left ⟨by omega, by omega⟩
      have after : tickingCount now row' = 0 := by
        unfold tickingCount
        rw [ite_eq_right (not_not_intro clear), state, timers, conn.Timers.NONE_eq]
        simp only [TcpLayerTopTimersBurstSent.timerReached_far, liveCount_closed _ _ state]
      rcases Nat.lt_or_eq_of_le probe with lower | same
      · exact Or.inl lower
      · exact Or.inr ⟨same, Or.inl (by omega)⟩
  · obtain ⟨_, rfl⟩ := tick_if_not_deferred_deferred iR iM eR eM now row row' res runs h
    exact rowBurstLe_refl now _

#print axioms retransmission_allowed_burst_le
#print axioms plan_row_burst_le
#print axioms tick_burst_le
#print axioms tick_if_not_deferred_burst_le

end TcpLayerTopTimersBurstRows
