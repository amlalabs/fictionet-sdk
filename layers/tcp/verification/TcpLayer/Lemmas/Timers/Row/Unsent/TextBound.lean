import FictionetLayerTcp
import TcpLayer.Effect.Seq.Sub0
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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanNewTxFacts
import TcpLayer.Lemmas.Timers.Plan.PlanNeNothingOfUnsentPos
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Assemble.RunsFirstHole
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Effect.Output.PlanLost
import TcpLayer.Effect.Output.PlanNewText
import TcpLayer.Effect.Output.PlanNewTx
import TcpLayer.Effect.Output.PlanNew
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Lemmas.PathRetry.PlanFacts

/-! # TcpLayerTopTimersRowUnsent: the planned text fits the unsent bytes -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersBurst (planOccupies rowAtClock_same rowAtClock_result_same)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersRowUnsent

/-! ## Section 4B: `prepare_row_buf_bound`, concrete `write`/`sent`/`unsent`, and relational `TcpTopRel` preservation -/

section Section4B_UnsentRel

open TcpLayerTopFrame




local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

private theorem plan_first_buf_bound {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hpos : 0 < pl.text.val)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) :
    c.incarnation.send.una.val ≤ pl.seq.val ∧
      (pl.seq.val - c.incarnation.send.una.val) + pl.text.val ≤ c.send_buffer.len.val := by
  match (TcpEffect.plan_first_effect iR iM eR eM c (some pl)).mp h with
  | .probe (unsent := u0) (unsent_ok := hu0) (probe := hc) .. =>
    obtain ⟨u1, hu1, hu1v⟩ := TcpLayerTopTimersPlan.unsent_total iR iM eR eM c
    rw [hu1, Result.ok.injEq] at hu0
    subst hu0
    unfold TcpEffect.planFirstZeroWinProbe at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hupos : 0 < u1.val := hc.1.2
    have h1 : (1#u64 : U64).val = 1 := rfl
    dsimp only
    omega
  | .planned (hStart := hs) (start := start) (avail := avail)
      (from_ok := hfr) (hole_ok := hfh) (span := hspan)
      (min1_ok := ht0) (min2_ok := ht) (again_ok := hp) .. =>
    have hfrv := TcpEffect.max64_val hfr
    obtain ⟨h1, _⟩ := by
      cases (TcpEffect.runs_first_hole_effect _ _ _ _ _ _).mp hfh with
      | @mk _ _ _ hhole => exact TcpLayerSegmentOut.first_hole_bounds _ _ _ _ _ _ hhole
    have hcast : (UScalar.cast UScalarTy.U64 c.send_buffer.len).val = c.send_buffer.len.val := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
      have hb := c.send_buffer.len.hBounds
      simp only [UScalar.size, UScalarTy.numBits] at hb ⊢
      rcases System.Platform.numBits_eq with e | e <;> simp [e] at hb <;> omega
    have hsab : c.incarnation.send.una.val ≤ start.val ∧
        (0 < avail.val → (start.val - c.incarnation.send.una.val) + avail.val ≤ c.send_buffer.len.val) := by
      match hspan with
      | .hole (off_ok := hoff) (held_ok := hheld) (avail_ok := hi4) .. =>
        have hoffv := TcpLayerScoreboard.sub0_val hoff
        have hheldv := TcpLayerScoreboard.sub0_val hheld
        have hi4v := TcpEffect.min64_val hi4
        refine ⟨by omega, fun hav => by omega⟩
      | .no_hole (avail_ok := hi3) .. =>
        have hi3v := TcpEffect.min64_val hi3
        exact ⟨le_refl _, fun _ => by omega⟩
    have ht0v := TcpEffect.min64_val ht0
    have htv := TcpEffect.min64_val ht
    obtain ⟨e1, e2⟩ := TcpLayerSegmentOut.plan_again_fields iR iM eR eM _ _ _ _ hp
    rw [e2] at hpos
    rw [e1, e2]
    exact ⟨hsab.1, by have := hsab.2 (by omega); omega⟩

private theorem plan_lost_buf_bound {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hpos : 0 < pl.text.val)
    (h : output.Conn.plan_lost iR iM eR eM c = ok (some pl)) :
    c.incarnation.send.una.val ≤ pl.seq.val ∧
      (pl.seq.val - c.incarnation.send.una.val) + pl.text.val ≤ c.send_buffer.len.val := by
  match (TcpEffect.plan_lost_effect iR iM eR eM c (some pl)).mp h with
  | .planned (hStart := hs) (from_ok := hfr) (hole_ok := hfh) (offset_ok := hoff)
      (held_ok := hheld) (min_held_ok := hi4) (min_mss_ok := hi6) (text_ok := htxt)
      (plan_ok := hp) .. =>
    have hfrv := TcpEffect.max64_val hfr
    obtain ⟨h1, _⟩ := by
      cases (TcpEffect.runs_first_hole_effect _ _ _ _ _ _).mp hfh with
      | @mk _ _ _ hhole => exact TcpLayerSegmentOut.first_hole_bounds _ _ _ _ _ _ hhole
    have hcast : (UScalar.cast UScalarTy.U64 c.send_buffer.len).val = c.send_buffer.len.val := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
      have hb := c.send_buffer.len.hBounds
      simp only [UScalar.size, UScalarTy.numBits] at hb ⊢
      rcases System.Platform.numBits_eq with e | e <;> simp [e] at hb <;> omega
    have hoffv := TcpLayerScoreboard.sub0_val hoff
    have hheldv := TcpLayerScoreboard.sub0_val hheld
    have hi4v := TcpEffect.min64_val hi4
    have hi6v := TcpEffect.min64_val hi6
    have htxtv := TcpEffect.min64_val htxt
    obtain ⟨e1, e2⟩ := TcpLayerSegmentOut.plan_again_fields iR iM eR eM _ _ _ _ hp
    rw [e2] at hpos
    rw [e1, e2]
    refine ⟨by omega, by omega⟩

theorem plan_text_le_unsent {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (source : conn.Conn B E) (pl : output.Plan)
    (hpos : 0 < pl.text.val)
    (huna_next : source.incarnation.state ≠ .SynSent ∧ source.incarnation.state ≠ .SynReceived →
      source.incarnation.send.una.val ≤ source.incarnation.send.next.val)
    (hp : output.Conn.plan iR iM eR eM source = ok (.Segment pl)) :
    source.incarnation.send.una.val ≤ pl.seq.val ∧
      (pl.seq.val - source.incarnation.send.una.val) + pl.text.val ≤ source.send_buffer.len.val := by
  have son : ∀ o, output.segment_or_nothing o = ok (.Segment pl) → o = some pl :=
    fun _ ho => TcpEffect.segment_or_nothing_segment.mp ho
  have hack_text0 : ∀ (c : conn.Conn B E),
      output.Conn.plan_ack iR iM eR eM c = ok (some pl) → False := by
    intro c ho
    have hq := (TcpLayerTopTimersBurstSent.plan_ack_quiet iR iM eR eM c pl ho).1
    rw [hq] at hpos; exact Nat.lt_irrefl 0 hpos
  have hsyn_text0 : ∀ (c : conn.Conn B E) (f : U8),
      output.Conn.plan_syn iR iM eR eM c f = ok (some pl) → False := by
    intro c f hs
    cases (TcpEffect.plan_syn_effect _ _ _ _ _ _ _).mp hs with
    | syn _ =>
      simp at hpos
    | ack _ hs =>
      exact hack_text0 c hs
  have hnew_text : ∀ (u t : U64),
      u.val = source.send_buffer.len.val - (source.incarnation.send.next.val - source.incarnation.send.una.val) →
      t.val ≤ u.val →
      output.Conn.plan_new_text iR iM eR eM source u t = ok (.Segment pl) →
      pl.seq = source.incarnation.send.next ∧ pl.text.val ≤ u.val := by
    intro u t _ htu hnt
    have hnt_aux : ∀ out, TcpEffect.PlanNewTextRun iR iM eR eM source u t out →
        out = output.Planned.Segment pl →
        pl.seq = source.incarnation.send.next ∧ pl.text.val ≤ u.val := by
      intro out hrun heq
      match hrun with
      | .segment _ _ =>
        obtain rfl := output.Planned.Segment.inj heq
        exact ⟨rfl, htu⟩
      | .persist (fits := f) _ _ _ hc hf =>
        have hfb := TcpLayerSegmentOut.fits_bounds iR iM eR eM source u source.incarnation.agreed.send_mss f hf
        unfold TcpEffect.planNewTextPersistGuard at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hugt : 0 < u.val := hc.1.2
        obtain rfl := output.Planned.Segment.inj heq
        by_cases hgt : f > 0#u64 <;> simp only [hgt, ↓reduceIte]
        · exact ⟨True.intro, hfb.2.2⟩
        · exact ⟨True.intro, by show 1 ≤ u.val; omega⟩
      | .keep_alive .. =>
        obtain rfl := output.Planned.Segment.inj heq
        simp at hpos
      | .ack _ _ _ _ _ ho =>
        obtain rfl := output.Planned.Segment.inj heq
        exact (hack_text0 source ho).elim
      | .no_ack .. =>
        by_cases hu : u > 0#u64 <;> simp [hu] at heq
    exact hnt_aux _ ((TcpEffect.plan_new_text_effect iR iM eR eM source u t (.Segment pl)).mp hnt) rfl
  have hnew_tx : ∀ (u : U64) (counted : Bool),
      u.val = source.send_buffer.len.val - (source.incarnation.send.next.val - source.incarnation.send.una.val) →
      output.Conn.plan_new_tx iR iM eR eM source u counted = ok (.Segment pl) →
      pl.seq = source.incarnation.send.next ∧ pl.text.val ≤ u.val := by
    intro u counted _ htx
    have htail_aux : ∀ {mss tsRoom : U64} {epHolds : Bool} {out : output.Planned},
        TcpEffect.PlanNewTxTail iR iM eR eM source u mss tsRoom epHolds out →
        out = output.Planned.Segment pl →
        pl.seq = source.incarnation.send.next ∧ pl.text.val ≤ u.val := by
      intro mss tsRoom epHolds out htail heq
      match htail with
      | .persist_probe (fits := f) (persist_guard := hc) (fits_ok := hi0) (min_ok := minRun) .. =>
        have hi0b := TcpLayerSegmentOut.fits_bounds iR iM eR eM source u mss _ hi0
        unfold TcpEffect.planNewTxPersistGuard at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hugt : 0 < u.val := hc.1.1.2
        obtain rfl := output.Planned.Segment.inj heq
        by_cases hgt : f > 0#u64 <;> simp only [hgt, ↓reduceIte]
        · have bound := TcpEffect.min64_val minRun
          exact ⟨True.intro, by omega⟩
        · exact ⟨True.intro, by show 1 ≤ u.val; omega⟩
      | .keep_alive .. =>
        obtain rfl := output.Planned.Segment.inj heq
        simp at hpos
      | .ack _ _ _ ho =>
        obtain rfl := output.Planned.Segment.inj heq
        exact (hack_text0 source ho).elim
      | .no_ack .. =>
        by_cases hu : u > 0#u64 <;> simp [hu] at heq
    match (TcpEffect.plan_new_tx_effect iR iM eR eM source u counted (.Segment pl)).mp htx with
    | .ecn_hold _ hecn =>
      rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at hecn
      obtain ⟨mss, -, hecn⟩ := bind_ok_inv hecn
      obtain ⟨ts_room, -, hecn⟩ := bind_ok_inv hecn
      obtain ⟨rtx, -, hecn⟩ := bind_ok_inv hecn
      split at hecn
      · obtain ⟨i, hi, hecn⟩ := bind_ok_inv hecn
        have hib := TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM source u mss i hi
        obtain ⟨i1, hi1, hecn⟩ := bind_ok_inv hecn
        have hi1m := TcpEffect.min64_val hi1
        obtain ⟨text, htext, hecn⟩ := bind_ok_inv hecn
        have htm := TcpEffect.min64_val htext
        split at hecn
        · obtain ⟨fin, -, hecn⟩ := bind_ok_inv hecn
          obtain ⟨_, -, hecn⟩ := bind_ok_inv hecn
          split at hecn
          · obtain ⟨_, -, hecn⟩ := bind_ok_inv hecn
            have e := ok_inj hecn; simp only [output.Planned.Segment.injEq] at e; subst e
            have h_ti1 : text.val ≤ i1.val := htm ▸ Nat.min_le_left _ _
            have h_i1i : i1.val ≤ i.val := hi1m ▸ Nat.min_le_left _ _
            have h_iu : i.val ≤ u.val := hib.2
            exact ⟨rfl, by dsimp only; omega⟩
          · have e := ok_inj hecn; simp only [output.Planned.Segment.injEq] at e; subst e
            have h_ti1 : text.val ≤ i1.val := htm ▸ Nat.min_le_left _ _
            have h_i1i : i1.val ≤ i.val := hi1m ▸ Nat.min_le_left _ _
            have h_iu : i.val ≤ u.val := hib.2
            exact ⟨rfl, by dsimp only; omega⟩
        · obtain ⟨_, -, hecn⟩ := bind_ok_inv hecn
          split at hecn
          · obtain ⟨_, -, hecn⟩ := bind_ok_inv hecn
            have e := ok_inj hecn; simp only [output.Planned.Segment.injEq] at e; subst e
            simp at hpos
          · obtain ⟨b2, -, hecn⟩ := bind_ok_inv hecn
            split at hecn
            · obtain ⟨_, -, hecn⟩ := bind_ok_inv hecn
              have e := ok_inj hecn; simp only [output.Planned.Segment.injEq] at e; subst e
              simp at hpos
            · obtain ⟨o, ho, hecn⟩ := bind_ok_inv hecn
              cases o with
              | none => dsimp only at hecn; split at hecn <;> cases ok_inj hecn
              | some p =>
                have e := ok_inj hecn; simp only [output.Planned.Segment.injEq] at e; subst e
                exact (hack_text0 _ ho).elim
      · obtain ⟨fin, -, hecn⟩ := bind_ok_inv hecn
        split at hecn
        · obtain ⟨_, -, hecn⟩ := bind_ok_inv hecn
          have e := ok_inj hecn; simp only [output.Planned.Segment.injEq] at e; subst e
          simp at hpos
        · obtain ⟨b2, -, hecn⟩ := bind_ok_inv hecn
          split at hecn
          · obtain ⟨_, -, hecn⟩ := bind_ok_inv hecn
            have e := ok_inj hecn; simp only [output.Planned.Segment.injEq] at e; subst e
            simp at hpos
          · obtain ⟨o, ho, hecn⟩ := bind_ok_inv hecn
            cases o with
            | none => dsimp only at hecn; split at hecn <;> cases ok_inj hecn
            | some p =>
              have e := ok_inj hecn; simp only [output.Planned.Segment.injEq] at e; subst e
              exact (hack_text0 _ ho).elim
    | .send (mss := mss) (text := text) (text_run := htrun) .. =>
      have htu : text.val ≤ u.val := by
        match htrun with
        | .no_room _ => exact Nat.zero_le _
        | .direct (sendable := i0) _ hi0 hraw _ =>
          have hraw_le := TcpEffect.min64_val hraw
          have hi0_u : i0.val ≤ u.val := by
            cases counted
            · exact (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM _ u mss i0 hi0).2
            · obtain ⟨t0, ht0, htle, _⟩ := TcpLayerSegmentOut.sendable_counted_bounds iR iM eR eM _ u mss i0 hi0
              exact le_trans htle (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM _ u mss t0 ht0).2
          omega
        | .sack_cwnd_full .. => exact Nat.zero_le _
        | .sack_capped (sendable := i0) (raw := raw) _ hi0 hraw _ _ _ _ _ _ hcap =>
          have hraw_le := TcpEffect.min64_val hraw
          have hcap_le := TcpEffect.min64_val hcap
          have hi0_u : i0.val ≤ u.val := by
            cases counted
            · exact (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM _ u mss i0 hi0).2
            · obtain ⟨t0, ht0, htle, _⟩ := TcpLayerSegmentOut.sendable_counted_bounds iR iM eR eM _ u mss i0 hi0
              exact le_trans htle (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM _ u mss t0 ht0).2
          omega
      exact ⟨rfl, htu⟩
    | .zero_text (tail_run := htail) .. => exact htail_aux htail rfl
    | .held_by_ep (tail_run := htail) .. => exact htail_aux htail rfl
  have hopen_case : source.incarnation.state ≠ .SynSent ∧ source.incarnation.state ≠ .SynReceived →
      output.Conn.plan_open iR iM eR eM source = ok (.Segment pl) →
      source.incarnation.send.una.val ≤ pl.seq.val ∧
        (pl.seq.val - source.incarnation.send.una.val) + pl.text.val ≤ source.send_buffer.len.val := by
    intro hns hopn
    have hun := huna_next hns
    have hnew_case : output.Conn.plan_new iR iM eR eM source = ok (.Segment pl) →
        pl.seq = source.incarnation.send.next ∧
        pl.text.val ≤ source.send_buffer.len.val - (source.incarnation.send.next.val - source.incarnation.send.una.val) := by
      intro hnw
      obtain ⟨u, hu, huv⟩ := TcpLayerTopTimersPlan.unsent_total iR iM eR eM source
      match (TcpEffect.plan_new_effect iR iM eR eM source (.Segment pl)).mp hnw with
      | .ack_only _ _ _ hoa hseg => exact (hack_text0 _ (son _ hseg ▸ hoa)).elim
      | .cold (unsent_ok := hu') (cold_ok := hcf) .. =>
        rw [hu, Result.ok.injEq] at hu'
        subst hu'
        have hcold : pl.seq = source.incarnation.send.next ∧ pl.text.val ≤ u.val := by
          cases (TcpEffect.plan_new_cold_effect iR iM eR eM source u (.Segment pl)).mp hcf with
          | limited_transmit hlim =>
            obtain ⟨_, hseq, hlen⟩ :=
              TcpLayerSegmentOut.plan_limited_transmit_bounds iR iM eR eM source u pl hlim
            exact ⟨hseq, hlen⟩
          | initial _ _ hinit =>
            match (TcpEffect.plan_new_initial_effect iR iM eR eM source u (.Segment pl)).mp hinit with
            | .cold_tx _ htx => exact hnew_tx u true huv htx
            | .hot_pos (text := t) _ _ hsc hnt =>
              obtain ⟨t0, ht0, htle, _⟩ :=
                TcpLayerSegmentOut.sendable_counted_bounds iR iM eR eM source u _ t hsc
              have hb0 := TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM source u _ t0 ht0
              exact hnew_text u t huv (le_trans htle hb0.2) hnt
            | .hot_zero _ _ hnt => exact hnew_text u 0#u64 huv (Nat.zero_le _) hnt
          | tx _ _ htx => exact hnew_tx u false huv htx
        exact ⟨hcold.1, by omega⟩
      | .warm_zero (unsent_zero := hu') (text_ok := hnt) .. =>
        rw [hu, Result.ok.injEq] at hu'
        subst hu'
        have ht := hnew_text 0#u64 0#u64 huv (Nat.zero_le _) hnt
        exact ⟨ht.1, by omega⟩
      | .warm_pos (text := t) (unsent_ok := hu') (sendable_ok := ht1)
          (text_ok := hnt) .. =>
        rw [hu, Result.ok.injEq] at hu'
        subst hu'
        have htu := (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM source u _ t ht1).2
        have ht := hnew_text u t huv htu hnt
        exact ⟨ht.1, by omega⟩
    cases (TcpEffect.plan_open_effect iR iM eR eM source _).mp hopn with
    | syn _ ho hopn => exact (hsyn_text0 source _ (son _ hopn ▸ ho)).elim
    | pathRetry _ _ _ retry _ =>
      obtain ⟨_, _, hu, _, _, hheld, _⟩ := TcpLayerFlight.plan_path_retry_retry_bounds retry hpos
      exact ⟨hu, hheld⟩
    | pathRetryAck _ _ _ _ _ ho1 => exact (hack_text0 _ ho1).elim
    | fresh _ _ _ hopn =>
      obtain ⟨hseq, htu⟩ := hnew_case hopn
      rw [hseq]
      have hdiff_le : source.incarnation.send.next.val - source.incarnation.send.una.val ≤
          source.send_buffer.len.val := by omega
      omega
    | owed _ _ hopn =>
      cases (TcpEffect.plan_owed_effect iR iM eR eM source (.Segment pl)).mp hopn with
      | none _ hopn =>
        obtain ⟨hseq, htu⟩ := hnew_case hopn
        rw [hseq]
        have hdiff_le : source.incarnation.send.next.val - source.incarnation.send.una.val ≤
            source.send_buffer.len.val := by omega
        omega
      | direct ho _ =>
        cases (TcpEffect.plan_resend_effect iR iM eR eM source (some pl)).mp ho with
        | first _ hfirst => exact plan_first_buf_bound iR iM eR eM source pl hpos hfirst
        | lost _ hlost => exact plan_lost_buf_bound iR iM eR eM source pl hpos hlost
      | held_ack _ _ ho1 => exact (hack_text0 _ ho1).elim
  cases (TcpEffect.plan_effect iR iM eR eM source _).mp hp with
  | ack _ ho hp => exact (hack_text0 _ (son _ hp ▸ ho)).elim
  | syn _ ho hp => exact (hsyn_text0 _ _ (son _ hp ▸ ho)).elim
  | synReceived _ hp =>
    cases (TcpEffect.plan_syn_received_effect iR iM eR eM source _).mp hp with
    | syn _ ho hp => exact (hsyn_text0 _ _ (son _ hp ▸ ho)).elim
    | fin _ _ _ => simp at hpos
    | ack _ _ ho hp => exact (hack_text0 _ (son _ hp ▸ ho)).elim
  | opened state hp =>
    exact hopen_case (by rcases state with e | e | e | e | e | e <;> simp [e]) hp

end Section4B_UnsentRel

end TcpLayerTopTimersRowUnsent
