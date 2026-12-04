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
    rw [output.Conn.plan, htw'] at hrun
    dsimp only at hrun
    obtain ⟨o, ho, hseg⟩ := bind_ok_inv hrun
    have htxt := plan_text_zero_of_plan_ack bR bM eR eM row o plan ho hseg
    rw [htxt] at hpos
    exact absurd hpos (by decide)
  · intro hss
    have hss' : row.incarnation.state = .SynSent := hss
    have hrun := hp
    rw [output.Conn.plan, hss'] at hrun
    dsimp only at hrun
    obtain ⟨o, ho, hseg⟩ := bind_ok_inv hrun
    have htxt := plan_text_zero_of_plan_syn bR bM eR eM row arrive.SYN o plan ho hseg
    rw [htxt] at hpos
    exact absurd hpos (by decide)
  · intro hsr
    have hsr' : row.incarnation.state = .SynReceived := hsr
    have hrun := hp
    rw [output.Conn.plan, hsr'] at hrun
    dsimp only at hrun
    unfold output.Conn.plan_syn_received at hrun
    split at hrun
    · obtain ⟨flags, _, hrun⟩ := bind_ok_inv hrun
      obtain ⟨o, ho, hseg⟩ := bind_ok_inv hrun
      have htxt := plan_text_zero_of_plan_syn bR bM eR eM row flags o plan ho hseg
      rw [htxt] at hpos
      exact absurd hpos (by decide)
    · obtain ⟨⟨f, b⟩, _, hrun⟩ := bind_ok_inv hrun
      cases b with
      | true =>
        simp only [↓reduceIte] at hrun
        split at hrun
        · obtain ⟨flags, _, hrun⟩ := bind_ok_inv hrun
          have heq := output.Planned.Segment.inj (ok_inj hrun)
          have htxt : plan.text = 0#u64 := by rw [← heq]
          rw [htxt] at hpos
          exact absurd hpos (by decide)
        · obtain ⟨o, ho, hseg⟩ := bind_ok_inv hrun
          have htxt := plan_text_zero_of_plan_ack bR bM eR eM _ o plan ho hseg
          rw [htxt] at hpos
          exact absurd hpos (by decide)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun
        obtain ⟨o, ho, hseg⟩ := bind_ok_inv hrun
        have htxt := plan_text_zero_of_plan_ack bR bM eR eM _ o plan ho hseg
        rw [htxt] at hpos
        exact absurd hpos (by decide)

private theorem plan_new_text_zero_of_empty {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan)
    (hrun : output.Conn.plan_new_text bR bM eR eM row 0#u64 0#u64 = ok (.Segment plan)) :
    plan.text = 0#u64 := by
  unfold output.Conn.plan_new_text at hrun
  obtain ⟨fin, _, hrun⟩ := bind_ok_inv hrun
  have hf0 : decide (0#u64 > 0#u64) = false := by decide
  simp only [hf0, Bool.false_or, lift, bind_ok] at hrun
  split at hrun
  · split at hrun
    · obtain ⟨_, _, hrun⟩ := bind_ok_inv hrun
      have heq := output.Planned.Segment.inj (ok_inj hrun)
      rw [← heq]
    · obtain ⟨_, _, hrun⟩ := bind_ok_inv hrun
      have heq := output.Planned.Segment.inj (ok_inj hrun)
      rw [← heq]
  · obtain ⟨b, _, hrun⟩ := bind_ok_inv hrun
    simp only [hf0, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrun
    obtain ⟨b1, _, hrun⟩ := bind_ok_inv hrun
    split at hrun
    · obtain ⟨_, _, hrun⟩ := bind_ok_inv hrun
      have heq := output.Planned.Segment.inj (ok_inj hrun)
      rw [← heq]
    · obtain ⟨o, ho, hrun⟩ := bind_ok_inv hrun
      cases o with
      | none =>
        simp only [hf0, show ¬(0#u64 > 0#u64) by decide, ↓reduceIte] at hrun
        cases ok_inj hrun
      | some p =>
        have heq := output.Planned.Segment.inj (ok_inj hrun)
        rw [← heq]
        exact plan_text_zero_of_plan_ack bR bM eR eM row (some p) p ho rfl

private theorem plan_new_zero_of_empty {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (hempty : row.send_buffer.len = 0#usize)
    (hrun : output.Conn.plan_new bR bM eR eM row = ok (.Segment plan)) :
    plan.text = 0#u64 := by
  have hcast : UScalar.cast .U64 row.send_buffer.len = 0#u64 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq, hempty]; rfl)
  have hunsent : conn.Conn.unsent bR bM eR eM row = ok 0#u64 := by
    unfold conn.Conn.unsent
    obtain ⟨sent0, hsent0, _⟩ := TcpLayerTopTimersTickRow.seq_sub0_spec
      row.incarnation.send.next row.incarnation.send.una
    rw [hsent0, bind_ok, hcast]
    simp only [lift, bind_ok]
    exact seq_sub0_zero_left sent0
  unfold output.Conn.plan_new at hrun
  rw [hunsent, bind_ok] at hrun
  have hf0 : decide (0#u64 > 0#u64) = false := by decide
  have hnew_tx_empty : ∀ (r0 : conn.Conn B E) (counted : Bool),
      output.Conn.plan_new_tx bR bM eR eM r0 0#u64 counted = ok (.Segment plan) →
      plan.text = 0#u64 := by
    intro r0 counted htx
    unfold output.Conn.plan_new_tx at htx
    split at htx
    · rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at htx
      obtain ⟨_, _, htx⟩ := bind_ok_inv htx
      obtain ⟨_, _, htx⟩ := bind_ok_inv htx
      obtain ⟨_, _, htx⟩ := bind_ok_inv htx
      simp only [hf0, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at htx
      obtain ⟨b, _, htx⟩ := bind_ok_inv htx
      split at htx
      · obtain ⟨_, _, htx⟩ := bind_ok_inv htx
        have heq := output.Planned.Segment.inj (ok_inj htx)
        rw [← heq]
      · obtain ⟨b2, _, htx⟩ := bind_ok_inv htx
        split at htx
        · obtain ⟨_, _, htx⟩ := bind_ok_inv htx
          have heq := output.Planned.Segment.inj (ok_inj htx)
          rw [← heq]
        · obtain ⟨o, ho, htx⟩ := bind_ok_inv htx
          cases o with
          | none =>
            simp only [hf0, show ¬(0#u64 > 0#u64) by decide, ↓reduceIte] at htx
            cases ok_inj htx
          | some p =>
            have heq := output.Planned.Segment.inj (ok_inj htx)
            rw [← heq]
            exact plan_text_zero_of_plan_ack bR bM eR eM r0 (some p) p ho rfl
    · obtain ⟨mss, _, htx⟩ := bind_ok_inv htx
      obtain ⟨ts_room, _, htx⟩ := bind_ok_inv htx
      obtain ⟨⟨r, in_fast⟩, _, htx⟩ := bind_ok_inv htx
      obtain ⟨b, _, htx⟩ := bind_ok_inv htx
      obtain ⟨_, _, htx⟩ := bind_ok_inv htx
      split at htx
      · simp only [hf0, show ¬(0#u64 > 0#u64) by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at htx
        obtain ⟨⟨s, r1, text⟩, htr, htx⟩ := bind_ok_inv htx
        obtain ⟨_, htr2⟩ := Prod.mk.inj (ok_inj htr)
        obtain ⟨_, rfl⟩ := Prod.mk.inj htr2
        obtain ⟨fin, _, htx⟩ := bind_ok_inv htx
        simp only [hf0, show ¬(0#u64 > 0#u64) by decide, Bool.false_or, lift, bind_ok] at htx
        split at htx
        · split at htx
          · obtain ⟨_, _, htx⟩ := bind_ok_inv htx
            split at htx <;> (have heq := output.Planned.Segment.inj (ok_inj htx); rw [← heq])
          · obtain ⟨_, _, htx⟩ := bind_ok_inv htx
            split at htx <;> (have heq := output.Planned.Segment.inj (ok_inj htx); rw [← heq])
        · obtain ⟨b1, _, htx⟩ := bind_ok_inv htx
          simp only [hf0, show ¬(0#u64 > 0#u64) by decide, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at htx
          obtain ⟨b2, _, htx⟩ := bind_ok_inv htx
          split at htx
          · obtain ⟨_, _, htx⟩ := bind_ok_inv htx
            have heq := output.Planned.Segment.inj (ok_inj htx)
            rw [← heq]
          · obtain ⟨o, ho, htx⟩ := bind_ok_inv htx
            cases o with
            | none =>
              simp only [hf0, show ¬(0#u64 > 0#u64) by decide, ↓reduceIte] at htx
              cases ok_inj htx
            | some p =>
              have heq := output.Planned.Segment.inj (ok_inj htx)
              rw [← heq]
              exact plan_text_zero_of_plan_ack bR bM eR eM _ (some p) p ho rfl
      · obtain ⟨b1, _, htx⟩ := bind_ok_inv htx
        simp only [hf0, show ¬(0#u64 > 0#u64) by decide, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at htx
        obtain ⟨b2, _, htx⟩ := bind_ok_inv htx
        split at htx
        · obtain ⟨_, _, htx⟩ := bind_ok_inv htx
          have heq := output.Planned.Segment.inj (ok_inj htx)
          rw [← heq]
        · obtain ⟨o, ho, htx⟩ := bind_ok_inv htx
          cases o with
          | none =>
            simp only [hf0, show ¬(0#u64 > 0#u64) by decide, ↓reduceIte] at htx
            cases ok_inj htx
          | some p =>
            have heq := output.Planned.Segment.inj (ok_inj htx)
            rw [← heq]
            exact plan_text_zero_of_plan_ack bR bM eR eM _ (some p) p ho rfl
  have hnew_cold_empty : ∀ (r0 : conn.Conn B E),
      output.Conn.plan_new_cold bR bM eR eM r0 0#u64 = ok (.Segment plan) →
      plan.text = 0#u64 := by
    intro r0 hcold
    unfold output.Conn.plan_new_cold at hcold
    obtain ⟨olt, holt, hcold⟩ := bind_ok_inv hcold
    have holt_none : olt = none := by
      unfold output.Conn.plan_limited_transmit at holt
      obtain ⟨fl, _, holt⟩ := bind_ok_inv holt
      split at holt
      · exact (ok_inj holt).symm
      · obtain ⟨i, _, holt⟩ := bind_ok_inv holt
        obtain ⟨i1, hi1, holt⟩ := bind_ok_inv holt
        rw [seq_min64_zero_left] at hi1
        obtain rfl := ok_inj hi1
        obtain ⟨i2, _, holt⟩ := bind_ok_inv holt
        obtain ⟨text, htxt, holt⟩ := bind_ok_inv holt
        rw [seq_min64_zero_left] at htxt
        obtain rfl := ok_inj htxt
        obtain ⟨lim, _, holt⟩ := bind_ok_inv holt
        obtain ⟨i5, _, holt⟩ := bind_ok_inv holt
        obtain ⟨limit, _, holt⟩ := bind_ok_inv holt
        obtain ⟨i6, _, holt⟩ := bind_ok_inv holt
        have h0eq : decide (0#u64 = 0#u64) = true := by decide
        simp only [h0eq, Bool.true_or, ↓reduceIte] at holt
        exact (ok_inj holt).symm
    subst holt_none
    obtain ⟨i, _, hcold⟩ := bind_ok_inv hcold
    split at hcold
    · unfold output.Conn.plan_new_initial at hcold
      obtain ⟨j, _, hcold⟩ := bind_ok_inv hcold
      split at hcold
      · exact hnew_tx_empty r0 true hcold
      · simp only [hf0, show ¬(0#u64 > 0#u64) by decide, Bool.false_eq_true, ↓reduceIte, bind_ok] at hcold
        exact plan_new_text_zero_of_empty bR bM eR eM _ plan hcold
    · exact hnew_tx_empty r0 false hcold
  simp only [↓reduceIte] at hrun
  obtain ⟨⟨f, b⟩, _, hrun⟩ := bind_ok_inv hrun
  obtain ⟨⟨ka, b1⟩, _, hrun⟩ := bind_ok_inv hrun
  cases b <;> cases b1 <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_and,
    Bool.false_and, Bool.not_true, Bool.not_false, decide_true, decide_false] at hrun
  · obtain ⟨i, _, hrun⟩ := bind_ok_inv hrun
    obtain ⟨i1, _, hrun⟩ := bind_ok_inv hrun
    obtain ⟨i2, _, hrun⟩ := bind_ok_inv hrun
    split at hrun
    · exact hnew_cold_empty _ hrun
    · simp only [hf0, show ¬(0#u64 > 0#u64) by decide, Bool.false_eq_true, ↓reduceIte, bind_ok] at hrun
      exact plan_new_text_zero_of_empty bR bM eR eM _ plan hrun
  · obtain ⟨i, _, hrun⟩ := bind_ok_inv hrun
    obtain ⟨i1, _, hrun⟩ := bind_ok_inv hrun
    obtain ⟨i2, _, hrun⟩ := bind_ok_inv hrun
    split at hrun
    · exact hnew_cold_empty _ hrun
    · simp only [hf0, show ¬(0#u64 > 0#u64) by decide, Bool.false_eq_true, ↓reduceIte, bind_ok] at hrun
      exact plan_new_text_zero_of_empty bR bM eR eM _ plan hrun
  · obtain ⟨o, ho, hseg⟩ := bind_ok_inv hrun
    exact plan_text_zero_of_plan_ack bR bM eR eM _ o plan ho hseg
  · obtain ⟨i, _, hrun⟩ := bind_ok_inv hrun
    obtain ⟨i1, _, hrun⟩ := bind_ok_inv hrun
    obtain ⟨i2, _, hrun⟩ := bind_ok_inv hrun
    split at hrun
    · exact hnew_cold_empty _ hrun
    · simp only [hf0, show ¬(0#u64 > 0#u64) by decide, Bool.false_eq_true, ↓reduceIte, bind_ok] at hrun
      exact plan_new_text_zero_of_empty bR bM eR eM _ plan hrun

theorem plan_open_zero_of_empty {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (hempty : row.send_buffer.len = 0#usize)
    (hrun : output.Conn.plan_open bR bM eR eM row = ok (.Segment plan)) :
    plan.text = 0#u64 := by
  have hcast : UScalar.cast .U64 row.send_buffer.len = 0#u64 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq, hempty]; rfl)
  unfold output.Conn.plan_open at hrun
  split at hrun
  · obtain ⟨flags, _, hrun⟩ := bind_ok_inv hrun
    obtain ⟨o, ho, hseg⟩ := bind_ok_inv hrun
    exact plan_text_zero_of_plan_syn bR bM eR eM row flags o plan ho hseg
  · obtain ⟨⟨r, b⟩, _, hrun⟩ := bind_ok_inv hrun
    let source : conn.Conn B E := { row with incarnation.resend := r }
    cases b with
    | true =>
      simp only [↓reduceIte] at hrun
      exact plan_new_zero_of_empty bR bM eR eM source plan hempty hrun
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun
      unfold output.Conn.plan_owed at hrun
      obtain ⟨o, ho, hrun⟩ := bind_ok_inv hrun
      cases o with
      | none => exact plan_new_zero_of_empty bR bM eR eM source plan hempty hrun
      | some p =>
        dsimp only at hrun
        obtain ⟨b0, _, hrun⟩ := bind_ok_inv hrun
        split at hrun
        · obtain ⟨o1, ho1, hrun⟩ := bind_ok_inv hrun
          cases o1 with
          | none => simp only [ok.injEq, reduceCtorEq] at hrun
          | some a =>
            have heq := output.Planned.Segment.inj (ok_inj hrun)
            rw [← heq]
            exact plan_text_zero_of_plan_ack bR bM eR eM _ (some a) a ho1 rfl
        · have heq := output.Planned.Segment.inj (ok_inj hrun)
          rw [← heq]
          unfold output.Conn.plan_resend at ho
          obtain ⟨⟨rr, br⟩, _, ho⟩ := bind_ok_inv ho
          cases br with
          | true =>
            simp only [↓reduceIte] at ho
            unfold output.Conn.plan_lost at ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨⟨hs, he⟩, _, ho⟩ := bind_ok_inv ho
            simp only [uncurry_apply_pair] at ho
            split at ho
            · cases ok_inj ho
            · simp only [lift, bind_ok, hcast] at ho
              obtain ⟨i1, _, ho⟩ := bind_ok_inv ho
              obtain ⟨held, hheld, ho⟩ := bind_ok_inv ho
              rw [seq_sub0_zero_left] at hheld
              obtain rfl := ok_inj hheld
              obtain ⟨_, _, ho⟩ := bind_ok_inv ho
              obtain ⟨i3, _, ho⟩ := bind_ok_inv ho
              obtain ⟨i4, hi4, ho⟩ := bind_ok_inv ho
              rw [seq_min64_zero_right] at hi4
              obtain rfl := ok_inj hi4
              obtain ⟨i5, _, ho⟩ := bind_ok_inv ho
              obtain ⟨i6, hi6, ho⟩ := bind_ok_inv ho
              rw [seq_min64_zero_left] at hi6
              obtain rfl := ok_inj hi6
              obtain ⟨text, htxt, ho⟩ := bind_ok_inv ho
              rw [seq_min64_zero_left] at htxt
              obtain rfl := ok_inj htxt
              simp only [show decide (0#u64 = 0#u64) = true by decide, Bool.true_or, ↓reduceIte] at ho
              cases ok_inj ho
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at ho
            unfold output.Conn.plan_first at ho
            obtain ⟨⟨_, _⟩, _, ho⟩ := bind_ok_inv ho; simp only [uncurry_apply_pair] at ho
            obtain ⟨u0, hu0, ho⟩ := bind_ok_inv ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            split at ho
            · rename_i hc
              exfalso
              obtain ⟨u1, hu1, hu1v⟩ := TcpLayerTopTimersPlan.unsent_total bR bM eR eM row
              have hu0' : conn.Conn.unsent bR bM eR eM row = ok u0 := hu0
              rw [hu1] at hu0'
              obtain rfl := ok_inj hu0'
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              have hupos : 0 < u1.val := hc.1.2
              have hlen0 : row.send_buffer.len.val = 0 := by rw [hempty]; rfl
              omega
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨⟨hs, he⟩, _, ho⟩ := bind_ok_inv ho
            obtain ⟨⟨start, avail⟩, hav, ho⟩ := bind_ok_inv ho
            have hav0 : avail = 0#u64 := by
              split at hav
              · simp only [lift, bind_ok, hcast] at hav
                obtain ⟨i2, _, hav⟩ := bind_ok_inv hav
                obtain ⟨held, hheld, hav⟩ := bind_ok_inv hav
                rw [seq_sub0_zero_left] at hheld
                obtain rfl := ok_inj hheld
                obtain ⟨_, _, hav⟩ := bind_ok_inv hav
                obtain ⟨i4, hi4, hav⟩ := bind_ok_inv hav
                rw [seq_min64_zero_right] at hi4
                obtain rfl := ok_inj hi4
                exact (Prod.mk.inj (ok_inj hav)).2.symm
              · simp only [lift, bind_ok, hcast] at hav
                obtain ⟨i1, _, hav⟩ := bind_ok_inv hav
                obtain ⟨i3, hi3, hav⟩ := bind_ok_inv hav
                rw [seq_min64_zero_right] at hi3
                obtain rfl := ok_inj hi3
                exact (Prod.mk.inj (ok_inj hav)).2.symm
            subst hav0
            simp only [lift, bind_ok] at ho
            obtain ⟨room, _, ho⟩ := bind_ok_inv ho
            obtain ⟨i2, _, ho⟩ := bind_ok_inv ho
            obtain ⟨i3, hi3, ho⟩ := bind_ok_inv ho
            rw [seq_min64_zero_left] at hi3
            obtain rfl := ok_inj hi3
            obtain ⟨i4, hi4, ho⟩ := bind_ok_inv ho
            rw [seq_min64_zero_left] at hi4
            obtain rfl := ok_inj hi4
            obtain ⟨p', hp', ho⟩ := bind_ok_inv ho
            have hpeq : p' = p := by
              split at ho
              · cases ok_inj ho
              · exact Option.some.inj (ok_inj ho)
            subst hpeq
            unfold output.Conn.plan_again at hp'
            obtain ⟨fin, _, hp'⟩ := bind_ok_inv hp'
            have hf0 : decide (0#u64 > 0#u64) = false := by decide
            simp only [hf0, show ¬(0#u64 > 0#u64) by decide, Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hp'
            split at hp'
            · rw [← ok_inj hp']
            · rw [← ok_inj hp']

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
  all_goals
    dsimp only [Part.Same]
    try rw [hframe.eq]
    repeat (first | exact rfl | apply And.intro)

end ReceiptAndPlus

#print axioms plan_text_pos_open_state
#print axioms cubicCaBounds_ge_of_open_ack_tail
end TcpLayerTopTimersIdleRestart
