import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.IdleRestart.RestartAfterIdleFullFrame
import TcpLayer.Lemmas.Timers.OfferRow.SentOctetsNilOfSentNewZero
import TcpLayer.Lemmas.Timers.Plan.PlanNeNothingOfUnsentPos
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Output.PlanAsk
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Conn.Unsent
import TcpLayer.Effect.Output.PlanNewText
import TcpLayer.Effect.Output.PlanNoResend
import TcpLayer.Effect.Output.PlanNewTx
import TcpLayer.Effect.Output.PlanEcnHold
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanLimitedTransmit
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Output.PlanLost
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Effect.Output.PlanAgain
import TcpLayer.Lemmas.PathRetry.PlanFacts

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersIdleRestart

section PlannerState

theorem plan_text_pos_open_state {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan)
    (hp : output.Conn.plan bR bM eR eM row = ok (.Segment plan))
    (hpos : plan.text > 0#u64) :
    HasFourTuple row.state ∧ row.state ≠ .TimeWait ∧
      row.state ≠ .SynSent ∧ row.state ≠ .SynReceived := by
  have four := TcpLayerTopTimersOfferRow.plan_segment_four_tuple bR bM eR eM row plan hp
  refine ⟨four, ?_, ?_, ?_⟩
  · intro htw
    have htw' : row.incarnation.state = .TimeWait := htw
    have hrun := hp
    rw [TcpEffect.plan_of_ackOnly _ _ _ _ (Or.inr (Or.inr htw'))] at hrun
    obtain ⟨o, ho, hseg⟩ := bind_ok_inv hrun
    have htxt := plan_text_zero_of_plan_ack bR bM eR eM row o plan ho hseg
    rw [htxt] at hpos
    exact absurd hpos (by decide)
  · intro hss
    have hss' : row.incarnation.state = .SynSent := hss
    have hrun := hp
    rw [TcpEffect.plan_of_synSent _ _ _ _ hss'] at hrun
    obtain ⟨o, ho, hseg⟩ := bind_ok_inv hrun
    have htxt := plan_text_zero_of_plan_syn bR bM eR eM row arrive.SYN o plan ho hseg
    rw [htxt] at hpos
    exact absurd hpos (by decide)
  · intro hsr
    have hsr' : row.incarnation.state = .SynReceived := hsr
    have hrun := hp
    rw [TcpEffect.plan_of_synReceived _ _ _ _ hsr'] at hrun
    have htxt : plan.text = 0#u64 := by
      cases (TcpEffect.plan_syn_received_effect bR bM eR eM row _).mp hrun with
      | syn _ ho hseg => exact plan_text_zero_of_plan_syn bR bM eR eM row _ _ plan ho hseg
      | fin _ _ _ => rfl
      | ack _ _ ho hseg => exact plan_text_zero_of_plan_ack bR bM eR eM _ _ plan ho hseg
    rw [htxt] at hpos
    exact absurd hpos (by decide)

private theorem plan_new_text_zero_of_empty {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan)
    (hrun : output.Conn.plan_new_text bR bM eR eM row 0#u64 0#u64 = ok (.Segment plan)) :
    plan.text = 0#u64 := by
  have go : ∀ out, TcpEffect.PlanNewTextRun bR bM eR eM row 0#u64 0#u64 out →
      out = .Segment plan → plan.text = 0#u64 := by
    intro out run heq
    match run with
    | .segment .. =>
      have e := output.Planned.Segment.inj heq; rw [← e]
    | .persist (fits_ok := hf) (fits_pos := hpos) .. =>
      have hle := (TcpLayerSegmentOut.fits_bounds bR bM eR eM row 0#u64 _ _ hf).2.2
      have hp : 0 < _ := hpos
      have z : (0#u64 : U64).val = 0 := rfl
      omega
    | .keep_alive .. =>
      have e := output.Planned.Segment.inj heq; rw [← e]
    | .ack (ack_ok := ho) .. =>
      have e := output.Planned.Segment.inj heq; rw [← e]
      exact plan_text_zero_of_plan_ack bR bM eR eM row (some _) _ ho rfl
    | .no_ack .. => exact absurd heq TcpEffect.held_or_nothing_ne_segment
  exact go _ ((TcpEffect.plan_new_text_effect bR bM eR eM row 0#u64 0#u64 _).mp hrun) rfl

private theorem plan_no_resend_zero_of_empty {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (hempty : row.send_buffer.len = 0#usize)
    (hrun : output.Conn.plan_no_resend bR bM eR eM row = ok (.Segment plan)) :
    plan.text = 0#u64 := by
  have hcast : UScalar.cast .U64 row.send_buffer.len = 0#u64 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq, hempty]; rfl)
  have hunsent : conn.Conn.unsent bR bM eR eM row = ok 0#u64 := by
    rw [conn.Conn.unsent_eq, hcast]
    exact congrArg ok (UScalar.eq_of_val_eq (by rw [Library.u64_saturating_sub_val]; exact Nat.zero_sub _))
  have hnew_tx_empty : ∀ (r0 : conn.Conn B E) (counted : Bool),
      output.Conn.plan_new_tx bR bM eR eM r0 0#u64 counted = ok (.Segment plan) →
      plan.text = 0#u64 := by
    intro r0 counted htx
    have goEcn : ∀ out, TcpEffect.PlanEcnHoldRun bR bM eR eM r0 0#u64 out →
        out = .Segment plan → plan.text = 0#u64 := by
      intro out run heq
      have goTail : ∀ out0, TcpEffect.PlanEcnHoldTail bR bM eR eM r0 0#u64 out0 →
          out0 = .Segment plan → plan.text = 0#u64 := by
        intro out0 tr heq0
        match tr with
        | .bare_fin .. =>
          have e := output.Planned.Segment.inj heq0; rw [← e]
        | .ask (ask_ok := hk) .. =>
          have e := output.Planned.Segment.inj heq0; rw [← e]
          exact (TcpEffect.plan_ask_some bR bM eR eM hk).2.2.1
        | .ack (ack_ok := ho) .. =>
          have e := output.Planned.Segment.inj heq0; rw [← e]
          exact plan_text_zero_of_plan_ack bR bM eR eM r0 (some _) _ ho rfl
        | .no_ack .. => exact absurd heq0 TcpEffect.held_or_nothing_ne_segment
      match run with
      | .data (can_send := hcan) .. => simp [TcpEffect.ecnHoldCanSend] at hcan
      | .zero_text (tail_run := htail) .. => exact goTail _ htail heq
      | .no_room (tail_run := htail) .. => exact goTail _ htail heq
    have goTail : ∀ {mss tsRoom : U64} {epHolds : Bool} {out : output.Planned},
        TcpEffect.PlanNewTxTail bR bM eR eM r0 0#u64 mss tsRoom epHolds out →
        out = .Segment plan → plan.text = 0#u64 := by
      intro mss tsRoom epHolds out run heq
      match run with
      | .persist_text (fits_ok := hf) (min_ok := hm) (fits_pos := hpos) .. =>
        have hle := (TcpLayerSegmentOut.fits_bounds bR bM eR eM r0 0#u64 _ _ hf).2.2
        have hmv := TcpEffect.min64_val hm
        have hp : 0 < _ := hpos
        have z : (0#u64 : U64).val = 0 := rfl
        omega
      | .ask (ask_ok := hk) .. =>
        have e := output.Planned.Segment.inj heq; rw [← e]
        exact (TcpEffect.plan_ask_some bR bM eR eM hk).2.2.1
      | .ack (ack_ok := ho) .. =>
        have e := output.Planned.Segment.inj heq; rw [← e]
        exact plan_text_zero_of_plan_ack bR bM eR eM r0 (some _) _ ho rfl
      | .no_ack .. => exact absurd heq TcpEffect.held_or_nothing_ne_segment
    have goTx : ∀ out, TcpEffect.PlanNewTxRun bR bM eR eM r0 0#u64 counted out →
        out = .Segment plan → plan.text = 0#u64 := by
      intro out run heq
      match run with
      | .ecn_hold (ecn_ok := hecn) .. =>
        rw [heq] at hecn
        exact goEcn _ ((TcpEffect.plan_ecn_hold_effect bR bM eR eM r0 0#u64 _).mp hecn) rfl
      | .send (text := text) (text_run := htext) .. =>
        have e := output.Planned.Segment.inj heq; rw [← e]
        match htext with
        | .no_room .. => rfl
        | .direct (has_room := hr) .. => simp [TcpEffect.planNewTxHasRoom] at hr
        | .sack_cwnd_full .. => rfl
        | .sack_capped (has_room := hr) .. => simp [TcpEffect.planNewTxHasRoom] at hr
      | .zero_text (tail_run := htail) .. => exact goTail htail heq
      | .held_by_ep (tail_run := htail) .. => exact goTail htail heq
    exact goTx _ ((TcpEffect.plan_new_tx_effect bR bM eR eM r0 0#u64 counted _).mp htx) rfl
  have hnew_cold_empty : ∀ (r0 : conn.Conn B E),
      output.Conn.plan_new_cold bR bM eR eM r0 0#u64 = ok (.Segment plan) →
      plan.text = 0#u64 := by
    intro r0 hcold
    have goCold : ∀ out, TcpEffect.PlanNewColdRun bR bM eR eM r0 0#u64 out →
        out = .Segment plan → plan.text = 0#u64 := by
      intro out run heq
      match run with
      | .awaits_ack (ack_ok := ack) .. =>
        obtain rfl := output.Planned.Segment.inj heq
        exact plan_text_zero_of_plan_ack bR bM eR eM r0 (some _) _ ack rfl
      | .awaits .. => cases heq
      | .limited_transmit (lt_ok := hlt) .. =>
        have e := output.Planned.Segment.inj heq; rw [e] at hlt
        have goLt : ∀ o, TcpEffect.PlanLimitedTransmitRun bR bM eR eM r0 0#u64 o →
            o = some plan → False := by
          intro o rLt heqLt
          match rLt with
          | .no_credit .. | .skipped .. | .blocked .. => cases heqLt
          | .planned (room := room) (umin_ok := humin) (text_ok := htxt) (not_blocked := hnb) .. =>
            rw [seq_min64_zero_left] at humin
            obtain rfl := ok_inj humin
            rw [seq_min64_zero_left] at htxt
            obtain rfl := ok_inj htxt
            have htrue : TcpEffect.planLimitedTransmitBlocked 0#u64 room = true := by
              simp [TcpEffect.planLimitedTransmitBlocked]
            rw [htrue] at hnb; cases hnb
        exact False.elim (goLt _ ((TcpEffect.plan_limited_transmit_effect bR bM eR eM r0 0#u64 _).mp hlt) rfl)
      | .initial (initial_ok := hi) .. =>
        rw [heq] at hi
        have goInit : ∀ out0, TcpEffect.PlanNewInitialRun bR bM eR eM r0 0#u64 out0 →
            out0 = .Segment plan → plan.text = 0#u64 := by
          intro out0 rInit heq0
          match rInit with
          | .cold_tx (tx_ok := htx) .. =>
            rw [heq0] at htx
            exact hnew_tx_empty r0 true htx
          | .hot_pos (pos := hpos) .. =>
            exact absurd hpos (by decide)
          | .hot_zero (text_ok := htxt) .. =>
            rw [heq0] at htxt
            exact plan_new_text_zero_of_empty bR bM eR eM r0 plan htxt
        exact goInit _ ((TcpEffect.plan_new_initial_effect bR bM eR eM r0 0#u64 _).mp hi) rfl
      | .tx (tx_ok := htx) .. =>
        rw [heq] at htx
        exact hnew_tx_empty r0 false htx
    exact goCold _ ((TcpEffect.plan_new_cold_effect bR bM eR eM r0 0#u64 _).mp hcold) rfl
  have goNew : ∀ out, TcpEffect.PlanNoResendRun bR bM eR eM row out →
      out = .Segment plan → plan.text = 0#u64 := by
    intro out run heq
    match run with
    | .ack_only (ack_ok := ho) (seg_ok := hseg) .. =>
      rw [heq] at hseg
      exact plan_text_zero_of_plan_ack bR bM eR eM row _ plan ho hseg
    | .cold (unsent_ok := hu) (cold_ok := hcold) .. =>
      rw [hunsent, Result.ok.injEq] at hu
      subst hu
      rw [heq] at hcold
      exact hnew_cold_empty row hcold
    | .warm_zero (text_ok := htxt) .. =>
      rw [heq] at htxt
      exact plan_new_text_zero_of_empty bR bM eR eM row plan htxt
    | .warm_pos (unsent_ok := hu) (unsent_pos := hpos) .. =>
      rw [hunsent, Result.ok.injEq] at hu
      subst hu
      cases hpos
  exact goNew _ ((TcpEffect.plan_no_resend_effect bR bM eR eM row _).mp hrun) rfl

theorem plan_open_zero_of_empty {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (hempty : row.send_buffer.len = 0#usize)
    (hrun : output.Conn.plan_open bR bM eR eM row = ok (.Segment plan)) :
    plan.text = 0#u64 := by
  have hcast : UScalar.cast .U64 row.send_buffer.len = 0#u64 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq, hempty]; rfl)
  cases (TcpEffect.plan_open_effect bR bM eR eM row _).mp hrun with
  | syn _ ho hseg => exact plan_text_zero_of_plan_syn bR bM eR eM row _ _ plan ho hseg
  | pathRetry _ _ _ retry _ =>
    apply UScalar.eq_of_val_eq
    by_contra hne
    have hpos : 0 < plan.text.val := by
      have z : (0#u64 : U64).val = 0 := rfl
      omega
    obtain ⟨_, _, _, _, _, hheld, _⟩ := TcpLayerFlight.plan_path_retry_retry_bounds retry hpos
    have hlen : row.send_buffer.len.val = 0 := by rw [hempty]; rfl
    omega
  | pathRetryAck _ _ _ _ _ ho1 => exact plan_text_zero_of_plan_ack bR bM eR eM _ (some _) _ ho1 rfl
  | fresh _ _ _ hrun => exact plan_no_resend_zero_of_empty bR bM eR eM row plan hempty hrun
  | owed _ _ hrun =>
    have goOwed : ∀ out, TcpEffect.PlanOwedRun bR bM eR eM row out →
        out = .Segment plan → plan.text = 0#u64 := by
      intro out run heq
      match run with
      | .none (new_ok := hn) .. =>
        rw [heq] at hn
        exact plan_no_resend_zero_of_empty bR bM eR eM row plan hempty hn
      | .held .. => cases heq
      | .held_ack (ack_some := ho1) .. =>
        have e := output.Planned.Segment.inj heq; subst e
        exact plan_text_zero_of_plan_ack bR bM eR eM _ (some _) _ ho1 rfl
      | .direct (resend_some := ho) .. =>
        have e := output.Planned.Segment.inj heq; rw [e] at ho
        cases (TcpEffect.plan_resend_effect bR bM eR eM row (some plan)).mp ho with
        | lost _ hlost =>
          have goLost : ∀ o, TcpEffect.PlanLostRun bR bM eR eM row o →
              o = some plan → plan.text = 0#u64 := by
            intro o rLost heqL
            match rLost with
            | .no_hole .. | .blocked .. => cases heqL
            | .planned (hStart := hs) (held_ok := hheld) (min_held_ok := hi4) (min_mss_ok := hi6)
                (text_ok := htxt) (not_blocked := hblk) .. =>
              rw [hcast, seq_sub0_zero_left] at hheld
              obtain rfl := ok_inj hheld
              rw [seq_min64_zero_right] at hi4
              obtain rfl := ok_inj hi4
              rw [seq_min64_zero_left] at hi6
              obtain rfl := ok_inj hi6
              rw [seq_min64_zero_left] at htxt
              obtain rfl := ok_inj htxt
              have htrue : TcpEffect.planLostBlocked row hs 0#u64 = true := by
                simp [TcpEffect.planLostBlocked]
              rw [htrue] at hblk; cases hblk
          exact goLost _ ((TcpEffect.plan_lost_effect bR bM eR eM row _).mp hlost) rfl
        | first _ hfirst =>
          have goFirst : ∀ o, TcpEffect.PlanFirstRun bR bM eR eM row o →
              o = some plan → plan.text = 0#u64 := by
            intro o rFirst heqF
            match rFirst with
            | .probe (unsent_ok := hu0) (probe := hc) .. =>
              exfalso
              obtain ⟨u1, hu1, hu1v⟩ := TcpLayerTopTimersPlan.unsent_total bR bM eR eM row
              have hu0' : conn.Conn.unsent bR bM eR eM row = ok _ := hu0
              rw [hu1] at hu0'
              obtain rfl := ok_inj hu0'
              simp only [TcpEffect.planFirstZeroWinProbe, Bool.and_eq_true, decide_eq_true_eq] at hc
              have hupos : 0 < u1.val := hc.1.2
              have hlen0 : row.send_buffer.len.val = 0 := by rw [hempty]; rfl
              omega
            | .dropped .. => cases heqF
            | .planned (start := start) (avail := avail) (span := hspan)
                (min1_ok := hi3) (min2_ok := hi4) (again_ok := hp') .. =>
              have e := Option.some.inj heqF; subst e
              have hav0 : avail = 0#u64 := by
                match hspan with
                | .hole (held_ok := hheld) (avail_ok := hav) .. =>
                  rw [hcast, seq_sub0_zero_left] at hheld
                  obtain rfl := ok_inj hheld
                  rw [seq_min64_zero_right] at hav
                  exact (ok_inj hav).symm
                | .no_hole (avail_ok := hav) .. =>
                  rw [hcast, seq_min64_zero_right] at hav
                  exact (ok_inj hav).symm
              subst hav0
              rw [seq_min64_zero_left] at hi3
              obtain rfl := ok_inj hi3
              rw [seq_min64_zero_left] at hi4
              obtain rfl := ok_inj hi4
              exact (TcpEffect.plan_again_fields bR bM eR eM hp').2
          exact goFirst _ ((TcpEffect.plan_first_effect bR bM eR eM row _).mp hfirst) rfl
    exact goOwed _ ((TcpEffect.plan_owed_effect bR bM eR eM row _).mp hrun) rfl

end PlannerState

section StepFacts

theorem cubicCaBounds_ge_of_open_ack_tail {M : Type} (a : Agreed) (tr : List (Entry M))
    {j : Nat} {x : Rx} {m : RecvMore} {pc : CongestionVars}
    (hlt : lastTrigger tr = some (j, .received x m))
    (hno_cong : (tr.drop (j + 1)).any Entry.isCongestion = false)
    (hcub : cubicOn (tr.take j) = true)
    (han : acksNew a (proj (tr.take j)) x = true)
    (hnorec : inRecovery a (tr.take j) = false)
    (hnoep : (lossEpisode a (tr.take j)).1 = none)
    (hpc : congestionNow (tr.take j) = some pc)
    (hss : pc.ssthresh < pc.cwnd) :
    pc.cwnd ≤ (cubicCaBounds a tr).1 := by
  have hjlt : j < tr.length := lastTrigger_lt_of_eq_some hlt
  have hjget : tr[j]? = some (.received x m) := lastTrigger_getElem? hlt
  have hjget' : tr[j]'hjlt = .received x m :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem hjlt, hjget])
  have hsplit : tr = tr.take j ++ (.received x m :: tr.drop (j + 1)) := by
    conv_lhs => rw [← List.take_append_drop j tr]
    rw [List.drop_eq_getElem_cons hjlt, hjget']
  have htail : ∀ e ∈ tr.drop (j + 1),
      e.isCongestion = false ∧ (∀ r m', e ≠ .received r m') ∧ (∀ t, e ≠ .timerExpired t) := by
    intro e he
    have hre := lastTrigger_reactions_after hlt e he
    have hnc : e.isCongestion = false := by
      cases hc : e.isCongestion with
      | false => rfl
      | true =>
        have htrue : (tr.drop (j + 1)).any Entry.isCongestion = true :=
          List.any_eq_true.mpr ⟨e, he, hc⟩
        rw [hno_cong] at htrue
        cases htrue
    refine ⟨hnc, ?_, ?_⟩
    · intro r m' heq; subst heq; cases hre
    · intro t heq; subst heq; cases hre
  let stepFn : Nat × Nat → List (Entry M) × Entry M → Nat × Nat := fun b pe =>
    match pe.2 with
    | .received x _ =>
      match congestionNow pe.1 with
      | some pc =>
        if (cubicOn pe.1 && acksNew a (proj pe.1) x && !inRecovery a pe.1 &&
            (lossEpisode a pe.1).1.isNone && decide (pc.ssthresh < pc.cwnd)) = true then
          (max (max b.1 pc.cwnd + (pc.smss + 1) / 2)
              (max b.2 pc.cwnd +
                (3 * ((sndState a (proj pe.1 ++ [.received x])).una - (sndState a (proj pe.1)).una).toNat *
                  pc.smss + pc.cwnd - 1) / pc.cwnd),
            max b.2 pc.cwnd +
              (3 * ((sndState a (proj pe.1 ++ [.received x])).una - (sndState a (proj pe.1)).una).toNat *
                pc.smss + pc.cwnd - 1) / pc.cwnd)
        else b
      | none => b
    | .congestion _ c =>
      match congestionNow pe.1 with
      | some pc => if c.cwnd < pc.cwnd then (0, 0) else b
      | none => (0, 0)
    | .timerExpired _ =>
      if ((earliestOutstanding a (proj pe.1)).isSome && !zeroWindowRegime a (proj pe.1)) = true
      then (0, 0) else b
    | _ => b
  have hfold_tail : ∀ (xs : List (List (Entry M) × Entry M)) (b : Nat × Nat),
      (∀ pe ∈ xs, pe.2.isCongestion = false ∧
        (∀ r m', pe.2 ≠ .received r m') ∧ (∀ t, pe.2 ≠ .timerExpired t)) →
      pc.cwnd ≤ b.1 → pc.cwnd ≤ (xs.foldl stepFn b).1 := by
    intro xs
    induction xs with
    | nil => intro b _ hb; exact hb
    | cons pe rest ih =>
      intro b hxs hb
      have hpe := hxs pe (List.mem_cons_self ..)
      have hstep_eq : stepFn b pe = b := by
        dsimp only [stepFn]
        cases h2 : pe.2 with
        | received r m' => exact absurd h2 (hpe.2.1 r m')
        | congestion t c =>
          have hc : (Entry.congestion t c : Entry M).isCongestion = true := rfl
          rw [← h2, hpe.1] at hc; cases hc
        | timerExpired t => exact absurd h2 (hpe.2.2 t)
        | _ => rfl
      rw [List.foldl_cons, hstep_eq]
      exact ih b (fun pe' hpe' => hxs pe' (List.mem_cons_of_mem _ hpe')) hb
  unfold cubicCaBounds
  dsimp only
  have hfn_eq :
      (fun (b : Nat × Nat) (pe : List (Entry M) × Entry M) =>
        match pe.2 with
        | .received x _ =>
          match congestionNow pe.1 with
          | some pc =>
            if (cubicOn pe.1 && acksNew a (proj pe.1) x && !inRecovery a pe.1 &&
                (lossEpisode a pe.1).1.isNone && decide (pc.ssthresh < pc.cwnd)) = true then
              (max (max b.1 pc.cwnd + (pc.smss + 1) / 2)
                  (max b.2 pc.cwnd +
                    (3 * ((sndState a (proj pe.1 ++ [.received x])).una - (sndState a (proj pe.1)).una).toNat *
                      pc.smss + pc.cwnd - 1) / pc.cwnd),
                max b.2 pc.cwnd +
                  (3 * ((sndState a (proj pe.1 ++ [.received x])).una - (sndState a (proj pe.1)).una).toNat *
                    pc.smss + pc.cwnd - 1) / pc.cwnd)
            else b
          | none => b
        | .congestion _ c =>
          match congestionNow pe.1 with
          | some pc => if c.cwnd < pc.cwnd then (0, 0) else b
          | none => (0, 0)
        | .timerExpired _ =>
          if (earliestOutstanding a (proj pe.1)).isSome && !zeroWindowRegime a (proj pe.1) then (0, 0)
          else b
        | _ => b) = stepFn := by
    funext b pe
    rcases pe with ⟨p, e⟩
    cases e <;> rfl
  change pc.cwnd ≤ (List.foldl stepFn (0, 0) (prefixes tr)).1
  rw [hsplit]
  have hpfx : prefixes (tr.take j ++ (.received x m :: tr.drop (j + 1))) =
      prefixes (tr.take j) ++ [(tr.take j, .received x m)] ++
        prefixesAux (tr.take j ++ [.received x m]) (tr.drop (j + 1)) := by
    unfold prefixes
    rw [prefixesAux_append_local [] (tr.take j) (.received x m :: tr.drop (j + 1)),
      List.nil_append]
    simp [prefixesAux, List.append_assoc]
  rw [hpfx, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  refine hfold_tail _ _ (fun pe hpe => htail pe.2 (mem_prefixesAux_snd hpe)) ?_
  have hcond : (cubicOn (tr.take j) && acksNew a (proj (tr.take j)) x &&
      !inRecovery a (tr.take j) && (lossEpisode a (tr.take j)).1.isNone &&
      decide (pc.ssthresh < pc.cwnd)) = true := by
    simp [hcub, han, hnorec, hnoep, hss]
  dsimp only [stepFn]
  rw [hpc]
  dsimp only
  rw [hcond]
  simp only [↓reduceIte]
  omega

end StepFacts

end TcpLayerTopTimersIdleRestart

namespace TcpLayerTopTimersIdleRestart

open TcpLayerTopFrame

section ReceiptAndPlus

/-- A restart after idle after a repair ends the repair's claim (`rowRepairHistory` reads a
later `.idleRestart` as it reads a loss or a timeout), so the history holds after it. -/
theorem repairHist_append_idleRestart {Bf Rn : Type}
    {restarted : conn.Conn Bf Rn} {inc inc' : Inc Msg} {t : Nat} {cv : CongestionVars}
    (hlog : entries inc'.log = entries inc.log ++ [.idleRestart t cv]) :
    rowRepairHistory restarted inc' := by
  unfold rowRepairHistory
  dsimp only
  rw [hlog]
  intro i x0 m0 _ hget _ hprem
  have hiL : i < (entries inc.log).length := lt_of_getElem?_snoc_ne_local hget (fun h => by cases h)
  exact False.elim (hprem (entries inc.log).length hiL (by simp) (.idleRestart t cv)
    (by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl))

/-- An idle restart keeps every part of the row but the congestion and CUBIC state. -/
theorem idleRestart_unchanged {B E : Type} {row restarted : conn.Conn B E}
    (hframe : IdleRestartFullFrame row restarted) :
    ∀ p, p ∉ idleRestartChangedParts → p.Same row restarted := by
  intro p hp
  cases p
  case congestion => exact absurd (by decide : Part.congestion ∈ idleRestartChangedParts) hp
  case cubic => exact absurd (by decide : Part.cubic ∈ idleRestartChangedParts) hp
  case repair => exact hframe.repair
  case probes => rw [hframe.eq]; exact ⟨rfl, id⟩
  all_goals
    dsimp only [Part.Same]
    try rw [hframe.eq]
    repeat (first | exact rfl | apply And.intro)

end ReceiptAndPlus

#print axioms plan_text_pos_open_state
#print axioms cubicCaBounds_ge_of_open_ack_tail
end TcpLayerTopTimersIdleRestart
