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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Plan.PlanNeNothingOfUnsentPos
import TcpLayer.Lemmas.Timers.Quiet.OfferAfterTickNonePreservesDeferred
import TcpLayer.Lemmas.Timers.Quiet.OfferNoneOwed

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRecoverable TcpLayerTopTimersWake
open TcpLayerStepClock TcpLayerTopTimersProgress TcpLayerTopTimersBurstRows
  TcpLayerTopTimersBurstHost TcpLayerTopTimersDeferred
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec min64_val max64_val sub0_val)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersQuiet

theorem plan_text_le_1460 {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hmss : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent → c.incarnation.state ≠ .TimeWait → c.incarnation.agreed.send_mss.val ≤ 1460)
    (hp : output.Conn.plan iR iM eR eM c = ok (output.Planned.Segment pl)) :
    pl.text.val ≤ 1460 := by
  have hseg : ∀ o, output.segment_or_nothing o = ok (output.Planned.Segment pl) → o = some pl := by
    intro o h; unfold output.segment_or_nothing at h
    cases o with
    | none => cases ok_inj h
    | some p => obtain rfl := output.Planned.Segment.inj (ok_inj h); rfl
  have htail_cold : ∀ (c1 : conn.Conn B E) (unsent m ts_room : U64) (cond : Bool),
      m.val ≤ 1460 →
      (if cond = true then do
          let i ← output.Conn.fits iR iM eR eM c1 unsent m
          let fits ← seq.min64 i ts_room
          let i1 ← lift (arrive.ACK ||| arrive.PSH)
          if fits > 0#u64 then ok (output.Planned.Segment { seq := c1.incarnation.send.next, text := fits, flags := i1 })
          else ok (output.Planned.Segment { seq := c1.incarnation.send.next, text := 1#u64, flags := i1 })
        else do
          let b1 ← match c1.incarnation.keep_alive_owed with | .No => ok false | .Owed => ok true
          if (b1 && (c1.incarnation.send.max = c1.incarnation.send.una)) && (¬ c1.incarnation.ack_owed) then do
            let i ← c1.incarnation.send.next - 1#u64
            ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
          else do
            let o ← output.Conn.plan_ack iR iM eR eM c1
            match o with
            | none => if unsent > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)) = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro c1 unsent m ts_room cond hm h
    split at h
    · obtain ⟨f0, hf0, h⟩ := bind_ok_inv h
      obtain ⟨f, hf, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      have h1 := fits_le_mss iR iM eR eM c1 unsent m f0 hf0
      have h2 := min64_val hf
      have h1u : (1#u64).val = 1 := rfl
      split at h <;> (obtain rfl := output.Planned.Segment.inj (ok_inj h); dsimp only; omega)
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        have h0u : (0#u64).val = 0 := rfl; dsimp only; omega
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h
        cases o with
        | none => by_cases hu : unsent > 0#u64 <;> simp [hu] at h
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          rw [plan_ack_text_zero iR iM eR eM c1 p ho]; exact Nat.zero_le _
  have hecn_hold : ∀ (c1 : conn.Conn B E) (unsent : U64),
      c1.incarnation.agreed.send_mss.val ≤ 1460 →
      output.Conn.plan_ecn_hold iR iM eR eM c1 unsent = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro c1 unsent hm h
    rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at h
    obtain ⟨m, hm_ok, h⟩ := bind_ok_inv h
    have hm_le := data_mss_cold_le iR iM eR eM c1 m hm_ok
    obtain ⟨ts_room, _, h⟩ := bind_ok_inv h
    obtain ⟨rr, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨i, hi, h⟩ := bind_ok_inv h
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      obtain ⟨txt, htxt, h⟩ := bind_ok_inv h
      have hi_le := sendable_unsent_le_mss iR iM eR eM c1 unsent m i hi
      have hi1_le := min64_val hi1
      have htxt_le := min64_val htxt
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        simp only [lift, bind_ok] at h
        split at h <;> (obtain rfl := output.Planned.Segment.inj (ok_inj h); dsimp only; omega)
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · simp only [lift, bind_ok] at h; obtain rfl := output.Planned.Segment.inj (ok_inj h)
          have h0u : (0#u64).val = 0 := rfl; dsimp only; omega
        · exact htail_cold c1 unsent m ts_room false (by omega) (by rw [ite_eq_right Bool.false_ne_true]; exact h)
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · simp only [lift, bind_ok] at h; obtain rfl := output.Planned.Segment.inj (ok_inj h)
        have h0u : (0#u64).val = 0 := rfl; dsimp only; omega
      · exact htail_cold c1 unsent m ts_room false (by omega) (by rw [ite_eq_right Bool.false_ne_true]; exact h)
  have hnew_tx : ∀ (c1 : conn.Conn B E) (unsent : U64) (counted : Bool),
      c1.incarnation.agreed.send_mss.val ≤ 1460 →
      output.Conn.plan_new_tx iR iM eR eM c1 unsent counted = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro c1 unsent counted hm h
    unfold output.Conn.plan_new_tx at h
    split at h
    · exact hecn_hold c1 unsent hm h
    · obtain ⟨m, hm_ok, h⟩ := bind_ok_inv h
      have hm_le := data_mss_cold_le iR iM eR eM c1 m hm_ok
      obtain ⟨ts_room, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨r, in_fast⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨hold, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨⟨s, r1, txt⟩, htxt, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        have htxt_le : txt.val ≤ m.val := by
          split at htxt
          · obtain ⟨i, hi, htxt⟩ := bind_ok_inv htxt
            obtain ⟨raw, hraw, htxt⟩ := bind_ok_inv htxt
            obtain ⟨⟨r2, b⟩, _, htxt⟩ := bind_ok_inv htxt; simp only [uncurry_apply_pair] at htxt
            obtain ⟨⟨s1, i1⟩, hi1, htxt⟩ := bind_ok_inv htxt; simp only [uncurry_apply_pair] at htxt
            have h1 := sendable_pick_le_mss iR iM eR eM _ counted unsent m i hi
            have h2 := min64_val hraw
            have h3 : i1.val ≤ raw.val := by
              split at hi1
              · obtain ⟨_, _, hi1⟩ := bind_ok_inv hi1
                obtain ⟨_, _, hi1⟩ := bind_ok_inv hi1
                simp only [lift, bind_ok] at hi1
                obtain ⟨_, _, hi1⟩ := bind_ok_inv hi1
                obtain ⟨_, _, hi1⟩ := bind_ok_inv hi1
                obtain ⟨t1, ht1, hi1⟩ := bind_ok_inv hi1
                obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hi1)
                split at ht1
                · obtain rfl := ok_inj ht1; exact Nat.zero_le _
                · have bound := min64_val ht1; omega
              · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hi1); exact le_refl _
            obtain ⟨_, _, rfl⟩ := Prod.mk.inj (ok_inj htxt)
            omega
          · obtain ⟨_, _, rfl⟩ := Prod.mk.inj (ok_inj htxt); exact Nat.zero_le _
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · simp only [lift, bind_ok] at h; obtain rfl := output.Planned.Segment.inj (ok_inj h); dsimp only; omega
          · obtain rfl := output.Planned.Segment.inj (ok_inj h); dsimp only; omega
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          let c2 : conn.Conn B E := { c1 with
            incarnation.send := s
            incarnation.congestion.recovery := r
            incarnation.congestion.repair := r1 }
          exact htail_cold c2 unsent m ts_room _ (by omega) h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        exact htail_cold { c1 with incarnation.congestion.recovery := r } unsent m ts_room _ (by omega) h
  have hnew_text : ∀ (c1 : conn.Conn B E) (unsent txt : U64),
      c1.incarnation.agreed.send_mss.val ≤ 1460 → txt.val ≤ c1.incarnation.agreed.send_mss.val →
      output.Conn.plan_new_text iR iM eR eM c1 unsent txt = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro c1 unsent txt hm htm h
    unfold output.Conn.plan_new_text at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · simp only [lift, bind_ok] at h; obtain rfl := output.Planned.Segment.inj (ok_inj h); dsimp only; omega
      · obtain rfl := output.Planned.Segment.inj (ok_inj h); dsimp only; omega
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨f, hf_ok, h⟩ := bind_ok_inv h
        simp only [lift, bind_ok] at h
        have hf_le := fits_le_mss iR iM eR eM c1 unsent c1.incarnation.agreed.send_mss f hf_ok
        have h1u : (1#u64).val = 1 := rfl
        split at h <;> (obtain rfl := output.Planned.Segment.inj (ok_inj h); dsimp only; omega)
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          have h0u : (0#u64).val = 0 := rfl; dsimp only; omega
        · obtain ⟨o, ho, h⟩ := bind_ok_inv h
          cases o with
          | none => by_cases hu : unsent > 0#u64 <;> simp [hu] at h
          | some p =>
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            rw [plan_ack_text_zero iR iM eR eM _ p ho]; exact Nat.zero_le _
  have hlimited (c1 : conn.Conn B E) (unsent : U64) (hm : c1.incarnation.agreed.send_mss.val ≤ 1460)
      (next : Result output.Planned) (keep : next = ok (.Segment pl) → pl.text.val ≤ 1460)
      (run : (do
        let offered ← output.Conn.plan_limited_transmit iR iM eR eM c1 unsent
        match offered with
        | none => next
        | some chosen => ok (.Segment chosen)) = ok (.Segment pl)) : pl.text.val ≤ 1460 := by
    obtain ⟨offered, limited, run⟩ := bind_ok_inv run
    cases offered with
    | none => exact keep run
    | some chosen =>
      obtain rfl := output.Planned.Segment.inj (ok_inj run)
      unfold output.Conn.plan_limited_transmit at limited
      obtain ⟨_, _, limited⟩ := bind_ok_inv limited
      split at limited
      · cases ok_inj limited
      · obtain ⟨mss, mssResult, limited⟩ := bind_ok_inv limited
        obtain ⟨room, roomResult, limited⟩ := bind_ok_inv limited
        obtain ⟨_, _, limited⟩ := bind_ok_inv limited
        obtain ⟨text, textResult, limited⟩ := bind_ok_inv limited
        obtain ⟨_, _, limited⟩ := bind_ok_inv limited
        simp only [lift, bind_ok] at limited
        obtain ⟨_, _, limited⟩ := bind_ok_inv limited
        obtain ⟨_, _, limited⟩ := bind_ok_inv limited
        split at limited
        · cases ok_inj limited
        · obtain rfl := Option.some.inj (ok_inj limited)
          have mssBound := data_mss_cold_le iR iM eR eM c1 mss mssResult
          have roomBound := min64_val roomResult
          have textBound := min64_val textResult
          dsimp only
          omega
  have hnew_cold : ∀ (c1 : conn.Conn B E) (unsent : U64),
      c1.incarnation.agreed.send_mss.val ≤ 1460 →
      output.Conn.plan_new_cold iR iM eR eM c1 unsent = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro c1 unsent hm h
    unfold output.Conn.plan_new_cold at h
    simp only [lift, bind_ok] at h
    split at h
    · unfold output.Conn.plan_new_initial at h
      simp only [lift, bind_ok] at h
      split at h
      · exact hlimited c1 unsent hm _ (hnew_tx c1 unsent true hm) h
      · apply hlimited c1 unsent hm _ _ h
        intro h
        obtain ⟨⟨a, txt⟩, hat, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        have hat_p : a = c1.incarnation.agreed ∧ txt.val ≤ c1.incarnation.agreed.send_mss.val := by
          split at hat
          · obtain ⟨t1, ht1, hat⟩ := bind_ok_inv hat
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
            exact ⟨rfl, sendable_pick_le_mss iR iM eR eM c1 true unsent c1.incarnation.agreed.send_mss t1 ht1⟩
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat); exact ⟨rfl, Nat.zero_le _⟩
        obtain ⟨rfl, htm⟩ := hat_p
        exact hnew_text c1 unsent txt hm htm h
    · exact hlimited c1 unsent hm _ (hnew_tx c1 unsent false hm) h
  have hnew_fast : ∀ (c1 : conn.Conn B E) (unsent : U64),
      c1.incarnation.agreed.send_mss.val ≤ 1460 →
      (do
        let (a, text) ←
          if unsent > 0#u64 then do
            let text1 ← output.Conn.sendable_unsent iR iM eR eM c1 unsent c1.incarnation.agreed.send_mss
            ok (c1.incarnation.agreed, text1)
          else ok (c1.incarnation.agreed, 0#u64)
        output.Conn.plan_new_text iR iM eR eM { c1 with incarnation := { c1.incarnation with agreed := a } } unsent text) =
          ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro c1 unsent hm h
    obtain ⟨⟨a, txt⟩, hat, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hat_p : a = c1.incarnation.agreed ∧ txt.val ≤ c1.incarnation.agreed.send_mss.val := by
      split at hat
      · obtain ⟨t1, ht1, hat⟩ := bind_ok_inv hat
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
        exact ⟨rfl, sendable_unsent_le_mss iR iM eR eM c1 unsent c1.incarnation.agreed.send_mss t1 ht1⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat); exact ⟨rfl, Nat.zero_le _⟩
    obtain ⟨rfl, htm⟩ := hat_p
    exact hnew_text c1 unsent txt hm htm h
  have hnew : ∀ (c1 : conn.Conn B E), c1.incarnation.agreed.send_mss.val ≤ 1460 →
      output.Conn.plan_new iR iM eR eM c1 = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro c1 hm h
    unfold output.Conn.plan_new at h
    obtain ⟨unsent, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨⟨f, b⟩, hfb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hf_eq : f = c1.incarnation.send.fin := by
        cases h1 : c1.incarnation.send.fin <;> rw [h1] at hfb <;> exact (Prod.mk.inj (ok_inj hfb)).1.symm
      obtain ⟨⟨owed, b1⟩, hob, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have howed_eq : owed = c1.incarnation.keep_alive_owed := by
        cases h1 : c1.incarnation.keep_alive_owed <;> rw [h1] at hob <;> exact (Prod.mk.inj (ok_inj hob)).1.symm
      subst hf_eq; subst howed_eq
      split at h
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h
        rw [plan_ack_text_zero iR iM eR eM _ pl (hseg o h ▸ ho)]; exact Nat.zero_le _
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        simp only [lift, bind_ok] at h
        split at h
        · exact hnew_cold _ unsent hm h
        · exact hnew_fast c1 unsent hm h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h
      · exact hnew_cold c1 unsent hm h
      · exact hnew_fast c1 unsent hm h
  have hopen : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent → c.incarnation.state ≠ .TimeWait →
      output.Conn.plan_open iR iM eR eM c = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro hft hns hntw h
    have hm := hmss hft hns hntw
    unfold output.Conn.plan_open at h
    split at h
    · simp only [lift, bind_ok] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      rw [plan_syn_text_zero iR iM eR eM c _ pl (hseg o h ▸ ho)]; exact Nat.zero_le _
    · obtain ⟨⟨r, b⟩, hrb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      split at h
      · exact hnew { c with incarnation.resend := r } hm h
      · unfold output.Conn.plan_owed at h
        obtain ⟨o, ho, h⟩ := bind_ok_inv h
        cases o with
        | none => exact hnew { c with incarnation.resend := r } hm h
        | some p =>
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
            cases o1 with
            | none => cases ok_inj h
            | some a =>
              obtain rfl := output.Planned.Segment.inj (ok_inj h)
              rw [plan_ack_text_zero iR iM eR eM _ _ ho1]; exact Nat.zero_le _
          have hp_eq : p = pl := output.Planned.Segment.inj (ok_inj h)
          subst hp_eq
          unfold output.Conn.plan_resend at ho
          obtain ⟨⟨_, _⟩, _, ho⟩ := bind_ok_inv ho; simp only [uncurry_apply_pair] at ho
          split at ho
          · unfold output.Conn.plan_lost at ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨⟨_, _⟩, _, ho⟩ := bind_ok_inv ho; simp only [uncurry_apply_pair] at ho
            split at ho
            · cases ok_inj ho
            · simp only [lift, bind_ok] at ho
              obtain ⟨_, _, ho⟩ := bind_ok_inv ho
              obtain ⟨_, _, ho⟩ := bind_ok_inv ho
              obtain ⟨_, _, ho⟩ := bind_ok_inv ho
              obtain ⟨_, _, ho⟩ := bind_ok_inv ho
              obtain ⟨_, _, ho⟩ := bind_ok_inv ho
              obtain ⟨m, hm_ok, ho⟩ := bind_ok_inv ho
              obtain ⟨i6, hi6, ho⟩ := bind_ok_inv ho
              obtain ⟨txt, htxt, ho⟩ := bind_ok_inv ho
              split at ho
              · cases ok_inj ho
              · obtain ⟨p1, hp1, ho⟩ := bind_ok_inv ho
                obtain rfl := Option.some.inj (ok_inj ho)
                have hte := plan_again_text_eq iR iM eR eM _ _ txt p1 hp1
                have hm_le := data_mss_le iR iM eR eM _ m hm_ok
                have hi6_le := min64_val hi6
                have htxt_le := min64_val htxt
                rw [hte]; dsimp only at hm_le; omega
          · unfold output.Conn.plan_first at ho
            obtain ⟨⟨_, _⟩, _, ho⟩ := bind_ok_inv ho; simp only [uncurry_apply_pair] at ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨m0, hm0_ok, ho⟩ := bind_ok_inv ho
            split at ho
            · rename_i hc
              obtain ⟨_, _, ho⟩ := bind_ok_inv ho
              obtain rfl := Option.some.inj (ok_inj ho)
              have hm_le := data_mss_le iR iM eR eM _ m0 hm0_ok
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              have hpos : 0 < m0.val := hc.2
              have h1 : (1#u64 : U64).val = 1 := rfl
              dsimp only at hm_le ⊢; omega
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨⟨_, _⟩, _, ho⟩ := bind_ok_inv ho; simp only [uncurry_apply_pair] at ho
            obtain ⟨⟨_, _⟩, _, ho⟩ := bind_ok_inv ho; simp only [uncurry_apply_pair] at ho
            simp only [lift, bind_ok] at ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨m, hm_ok, ho⟩ := bind_ok_inv ho
            obtain ⟨i3, hi3, ho⟩ := bind_ok_inv ho
            obtain ⟨i4, hi4, ho⟩ := bind_ok_inv ho
            obtain ⟨p1, hp1, ho⟩ := bind_ok_inv ho
            split at ho
            · cases ok_inj ho
            · obtain rfl := Option.some.inj (ok_inj ho)
              have hte := plan_again_text_eq iR iM eR eM _ _ i4 p1 hp1
              have hm_le := data_mss_le iR iM eR eM _ m hm_ok
              have hi3_le := min64_val hi3
              have hi4_le := min64_val hi4
              rw [hte]; dsimp only at hm_le; omega
  unfold output.Conn.plan at hp
  cases hst : c.incarnation.state <;> rw [hst] at hp <;> dsimp only at hp
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
    rw [plan_ack_text_zero iR iM eR eM c pl (hseg o hp ▸ ho)]; exact Nat.zero_le _
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
    rw [plan_ack_text_zero iR iM eR eM c pl (hseg o hp ▸ ho)]; exact Nat.zero_le _
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
    rw [plan_syn_text_zero iR iM eR eM c _ pl (hseg o hp ▸ ho)]; exact Nat.zero_le _
  · unfold output.Conn.plan_syn_received at hp
    split at hp
    · simp only [lift, bind_ok] at hp
      obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
      rw [plan_syn_text_zero iR iM eR eM c _ pl (hseg o hp ▸ ho)]; exact Nat.zero_le _
    · obtain ⟨⟨_, _⟩, _, hp⟩ := bind_ok_inv hp; simp only [uncurry_apply_pair] at hp
      split at hp
      · split at hp
        · simp only [lift, bind_ok] at hp; obtain rfl := output.Planned.Segment.inj (ok_inj hp)
          have : (0#u64).val = 0 := rfl; dsimp only; omega
        · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
          rw [plan_ack_text_zero iR iM eR eM _ pl (hseg o hp ▸ ho)]; exact Nat.zero_le _
      · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
        rw [plan_ack_text_zero iR iM eR eM _ pl (hseg o hp ▸ ho)]; exact Nat.zero_le _
  · exact hopen (by rw [hst]; trivial) (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h) hp
  · exact hopen (by rw [hst]; trivial) (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h) hp
  · exact hopen (by rw [hst]; trivial) (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h) hp
  · exact hopen (by rw [hst]; trivial) (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h) hp
  · exact hopen (by rw [hst]; trivial) (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h) hp
  · exact hopen (by rw [hst]; trivial) (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h) hp
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
    rw [plan_ack_text_zero iR iM eR eM c pl (hseg o hp ▸ ho)]; exact Nat.zero_le _

section QuietHost

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- If a row at `at_` has `COLD_DEFERRED` set before `Tcp.offer` returns `none` (with `owed_len = 0`
and `0 < cap`), then the resulting row at `at_` STILL has `COLD_DEFERRED` set. -/
theorem offer_none_preserves_deferred
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row row' : conn.Conn Bf Rn)
    (howed : s.owed_len = 0#usize)
    (hcap : ∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl → 0 < sl.length)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (hrow' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row'))
    (hdef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (h : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (none, s1)) :
    (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
  unfold Tcp.offer at h
  simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at h
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  rw [hrow] at hrow0; obtain rfl := ok_inj hrow0
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  by_cases hwfar : TcpLayerTier1.offerWakeActive row = true
  · simp only [hwfar, ↓reduceIte] at h
    obtain ⟨eff, _, h⟩ := bind_ok_inv h
    by_cases hle : row.incarnation.timers.wake <= eff
    · simp only [hle, ↓reduceIte] at h
      obtain ⟨_, hread0⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
      exact offer_after_tick_none_preserves_deferred mem hRows
        ({ s with rows := back0 (some row) } : Tcp M Bf Rn Rw Ow) s1 at_ now eff row row' howed hcap
        (by change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) at_ = _
            rw [hread0 at_]; simp)
        hrow' hdef h
    · simp only [hle, ↓reduceIte] at h
      exact offerTail_none_preserves_deferred mem hRows s s1 at_ now row row' back0 howed hcap hmut0 hrow' hdef h
  · simp only [hwfar, ↓reduceIte] at h
    exact offerTail_none_preserves_deferred mem hRows s s1 at_ now row row' back0 howed hcap hmut0 hrow' hdef h

end QuietHost
end TcpLayerTopTimersQuiet
