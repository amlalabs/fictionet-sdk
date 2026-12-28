import CodecMeaning.Copy
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import TcpProtoSpec.Endpoint
import RttProofs
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Sack.Recovery
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Effect.Output.LimitedTransmitRoom
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanLost
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Effect.Output.PlanLimitedTransmit
import TcpLayer.Effect.Output.PlanEcnHold
import TcpLayer.Effect.Output.PlanNewTx
import TcpLayer.Effect.Output.PlanNewText
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanNoResend
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Assemble.RunsFirstHole
import TcpLayer.Lemmas.Flight.Query

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerSegmentOut

open TcpLayerAcceptable (sub0_spec ok_of_spec)
open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok mul_ok usize_lt cast_usize_u64
  cast_u64_usize)

set_option quotPrecheck false in
/-- The board of a table: its first `len` rows, each `(start, end)`. A
notation, so no statement mentions a definition of this package. -/
local notation "board⟦" rows ", " len "⟧" =>
  List.map
    (fun r : fictionet_layer_tcp.assemble.Run =>
      (UScalar.val (fictionet_layer_tcp.assemble.Run.start r),
        UScalar.val (fictionet_layer_tcp.assemble.Run.«end» r)))
    (List.take (UScalar.val len) (rows).val)

section plan
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem plan_limited_transmit_bounds (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_limited_transmit iR iM eR eM c u = ok (some pl)) :
    LimitedTransmitPlanFor c u pl ∧ pl.seq = c.incarnation.send.next ∧ pl.text.val ≤ u.val ∧
      TcpEffect.LimitedTransmitRoomRun eR eM c true := by
  match (TcpEffect.plan_limited_transmit_effect iR iM eR eM c u (some pl)).mp h with
  | .planned (outOctets := flight) (counted := counted) (mss := mss) (text := text) (limit := limit) (room := left)
      (credit := hcredit) (flight_ok := hflight) (counted_ok := hcounted) (pipe_ok := hpipe)
      (no_skip := hunavailable)
      (mss_ok := hmss) (umin_ok := havail) (text_ok := htext) (two_mss_ok := hbonus)
      (limit_ok := hlimit) (room_ok := hleft) (not_blocked := hsize) .. =>
    obtain ⟨f, hf, hfv⟩ := ok_of_spec (sub0_spec c.incarnation.send.max c.incarnation.send.una)
    have hfv' : flight.val = c.incarnation.send.max.val - c.incarnation.send.una.val := by
      rw [ok_inj (hflight.symm.trans hf)]
      exact hfv
    have hconds : c.incarnation.ecn.timer_hold = false ∧
        c.incarnation.send.next = c.incarnation.send.max ∧
        (c.incarnation.congestion.cwnd.val ≤ flight.val ∨ counted = true) ∧
        TcpEffect.LimitedTransmitRoomRun eR eM c true := by
      unfold TcpEffect.planLimitedTransmitSkipped at hunavailable
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false',
        decide_eq_false_iff_not, not_ne_iff, not_lt] at hunavailable
      obtain ⟨⟨⟨hunheld, hnext⟩, hcw⟩, roomy⟩ := hunavailable
      exact ⟨hunheld, bne_eq_false_iff_eq.mp hnext, hcw,
        (TcpEffect.limited_transmit_room_effect iR iM eR eM c true).mp (roomy ▸ hpipe)⟩
    have hcreditNe : c.incarnation.send_cold.limited_credit ≠ 0#u8 := hcredit
    have hreached : c.incarnation.congestion.cwnd.val ≤ c.incarnation.send.max.val - c.incarnation.send.una.val ∨
        InitialSegmentsGone c := by
      rcases hconds.2.2.1 with hle | hcnt
      · exact Or.inl (hfv' ▸ hle)
      · exact Or.inr (initial_segments_gone iR iM eR eM c (hcnt ▸ hcounted))
    have hcond : c.incarnation.send_cold.limited_credit ≠ 0#u8 ∧ c.incarnation.ecn.timer_hold = false ∧
        c.incarnation.send.next = c.incarnation.send.max ∧
        (c.incarnation.congestion.cwnd.val ≤ c.incarnation.send.max.val - c.incarnation.send.una.val ∨
          InitialSegmentsGone c) :=
      ⟨hcreditNe, hconds.1, hconds.2.1, hreached⟩
    have hsizes : text ≠ 0#u64 ∧ text.val ≤ left.val := by
      simpa [TcpEffect.planLimitedTransmitBlocked, Bool.or_eq_true, not_or, not_lt] using hsize
    have hpositive : 0 < text.val := by
      apply Nat.pos_of_ne_zero
      intro hz
      exact hsizes.1 (UScalar.eq_of_val_eq hz)
    have hmss' := data_mss_cold_le iR iM eR eM c mss hmss
    have havail' := TcpEffect.min64_val havail
    have htext' := TcpEffect.min64_val htext
    have hlimit' := TcpEffect.min64_val hlimit
    have hbonus' := mul_ok _ _ _ hbonus
    have htwo : (2#u64 : U64).val = 2 := rfl
    rw [htwo] at hbonus'
    rw [core.num.U64.saturating_add_val_eq] at hlimit'
    obtain ⟨capacity, hcapacity, hcapacityVal⟩ := ok_of_spec (sub0_spec limit flight)
    have hleft' : left.val = limit.val - flight.val := by
      rw [ok_inj (hleft.symm.trans hcapacity)]
      exact hcapacityVal
    obtain ⟨credit, unheld, nextVal, cwnd⟩ := hcond
    have next : c.incarnation.send.next = c.incarnation.send.max := nextVal
    have hnv : c.incarnation.send.next.val = c.incarnation.send.max.val := congrArg UScalar.val next
    refine ⟨⟨next, credit, unheld, cwnd, hpositive, by dsimp only; omega, ?_, ?_, ?_⟩,
      rfl, by dsimp only; omega, hconds.2.2.2⟩
    · dsimp only
      omega
    · dsimp only
      omega
    · dsimp only
      by_cases hge : text.val ≥ u.val
      · have hge' : text ≥ u := hge
        simp [hge, hge']
      · have hge' : ¬ (text ≥ u) := hge
        simp [hge, hge']

theorem plan_limited_transmit_ok (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (hu : u.val = unsentLength c)
    (h : output.Conn.plan_limited_transmit iR iM eR eM c u = ok (some pl)) :
    PlanOk c pl ∧ pl.seq = c.incarnation.send.next ∧
      pl.flags = (if pl.text.val ≥ unsentLength c then arrive.ACK ||| arrive.PSH else arrive.ACK) ∧
      pl.text.val ≤ u.val := by
  obtain ⟨boundsFor, seqAtNext, length, _⟩ := plan_limited_transmit_bounds iR iM eR eM c u pl h
  have bounds := limitedTransmitPlan_of_for hu boundsFor
  have flags : pl.flags = if pl.text.val ≥ unsentLength c then arrive.ACK ||| arrive.PSH else arrive.ACK := by
    obtain ⟨_, _, _, _, _, _, _, _, flags⟩ := bounds
    exact flags
  exact ⟨Or.inl ⟨seqAtNext, Or.inr (Or.inr (Or.inr bounds))⟩, seqAtNext, flags, length⟩

/-- A fast retransmit, or a partial acknowledgment's (`plan_first`, RFC
5681 section 3.2 step 3, RFC 6582 section 3.2 step 3): from SND.UNA or
past it, no more than is outstanding and one segment. -/
theorem plan_first_ok (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) :
    c.incarnation.send.una.val ≤ pl.seq.val ∧ pl.text.val ≤ c.incarnation.send.max.val - pl.seq.val ∧
      pl.text.val ≤ c.incarnation.agreed.send_mss.val ∧
      (pl.seq = c.incarnation.send.una ∨ pl.seq.val + pl.text.val ≤ c.incarnation.send.max.val) := by
  match (TcpEffect.plan_first_effect iR iM eR eM c (some pl)).mp h with
  | .probe (mss := d0) (mss_ok := hd0) (probe := hc) .. =>
    have hd_le := data_mss_le iR iM eR eM _ d0 hd0
    simp only [TcpEffect.planFirstZeroWinProbe, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hum' : c.incarnation.send.una.val < c.incarnation.send.max.val := hc.1.1.1.2
    have hd1 : 0 < d0.val := hc.2
    have hsm : d0.val ≤ c.incarnation.agreed.send_mss.val := hd_le
    refine ⟨Nat.le_refl _, ?_, ?_, Or.inl rfl⟩ <;> simp <;> omega
  | .planned (mss := dm) (hStart := hs) (hEnd := he) (start := start) (avail := avail)
      (mss_ok := hdm) (from_ok := hfr) (hole_ok := hfh) (span := hspan)
      (room_ok := _) (min1_ok := ht0) (min2_ok := ht) (again_ok := hp) .. =>
    have hfrv := TcpEffect.max64_val hfr
    obtain ⟨h1, h2⟩ := by
      cases (TcpEffect.runs_first_hole_effect _ _ _ _ _ _).mp hfh with
      | @mk _ _ _ hhole => exact first_hole_bounds _ _ _ _ _ _ hhole
    have hsab : c.incarnation.send.una.val ≤ start.val ∧ avail.val ≤ c.incarnation.send.max.val - start.val ∧
        (start = c.incarnation.send.una ∨ start.val + avail.val ≤ c.incarnation.send.max.val) := by
      match hspan with
      | .hole (has_hole := hc) (hole_len_ok := hi3) (avail_ok := hi4) .. =>
        have hlt' : hs.val < he.val := by
          simp only [TcpEffect.planFirstHasHole, Bool.and_eq_true, decide_eq_true_eq] at hc
          exact hc.2
        have hmax := h2 hlt'
        obtain ⟨_, hi3v⟩ := sub_ok _ _ _ hi3
        have hi4v := TcpEffect.min64_val hi4
        exact ⟨by omega, by omega, Or.inr (by omega)⟩
      | .no_hole (sent_ok := hi1) (avail_ok := hi3) .. =>
        obtain ⟨i1', hi1', hi1v⟩ := ok_of_spec (sub0_spec c.incarnation.send.max c.incarnation.send.una)
        rw [hi1] at hi1'; obtain rfl := ok_inj hi1'
        have hi3v := TcpEffect.min64_val hi3
        exact ⟨le_refl _, by omega, Or.inl rfl⟩
    have hdm_le := data_mss_le iR iM eR eM c dm hdm
    have ht0v := TcpEffect.min64_val ht0
    have htv := TcpEffect.min64_val ht
    obtain ⟨e1, e2⟩ := plan_again_fields iR iM eR eM _ _ _ _ hp
    rw [e1, e2]
    exact ⟨hsab.1, by omega, by omega, hsab.2.2.imp id (fun hle => by omega)⟩

theorem plan_ecn_hold_ok (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (left : u.val ≤ unsentLength c)
    (h : output.Conn.plan_ecn_hold iR iM eR eM c u = ok (.Segment pl)) : PlanOk c pl := by
  have handle_tail : ∀ {out : output.Planned},
      TcpEffect.PlanEcnHoldTail iR iM eR eM c u out → out = .Segment pl → PlanOk c pl := by
    intro out ht heq
    match ht with
    | .bare_fin .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact Or.inl ⟨rfl, Or.inl rfl⟩
    | .keep_alive (ka_guard := hc2) (ka_seq := hi) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      obtain ⟨h1, h2⟩ := sub_ok _ _ _ hi
      have one : (1#u64 : U64).val = 1 := rfl
      have hmu : c.incarnation.send.max = c.incarnation.send.una := by
        simp only [TcpEffect.ecnHoldKeepAliveGuard, Bool.and_eq_true, decide_eq_true_eq] at hc2
        exact hc2.1.2
      refine Or.inr (Or.inr (Or.inr ⟨?_, rfl, hmu, rfl⟩))
      simp only; omega
    | .ack (ack_ok := ho) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact plan_ack_ok iR iM eR eM _ _ ho
    | .no_ack .. =>
      split at heq <;> cases heq
  match (TcpEffect.plan_ecn_hold_effect iR iM eR eM c u (.Segment pl)).mp h with
  | .data (mss := mss) (mss_ok := hmss) (avail_ok := hi)
      (min1_ok := hi1) (min2_ok := htext) .. =>
    have hmss_le := data_mss_cold_le iR iM eR eM c mss hmss
    have hiv := sendable_unsent_val iR iM eR eM c u mss _ hi
    have hle := (sendable_unsent_bounds iR iM eR eM c u mss _ hi).2
    have hi1v := TcpEffect.min64_val hi1
    have htv := TcpEffect.min64_val htext
    rcases hiv with h0 | ⟨h1, h2⟩
    · exact Or.inl ⟨rfl, Or.inl (by dsimp only; omega)⟩
    · exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)⟩
  | .zero_text (tail_run := ht) .. => exact handle_tail ht rfl
  | .no_room (tail_run := ht) .. => exact handle_tail ht rfl

/-- What `plan` chooses is one of `PlanOk`'s kinds. When the lost segments
of the scoreboard are owed (`Resend::Lost`), the segment may be the lost
one `plan_lost` gives (RFC 6675 section 4, `NextSeg` rule 1); it is a
retransmission of text sent before, `PlanOk`'s third kind, on a scoreboard
that is `Apart` with every run ending at or before the highest position
sent, under the storage law `PoolProofs.Lawful` for the scoreboard's
storage (`hlost`, which is asked for in no other state). -/
theorem plan_ok (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl))
    (hlost : c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧ ∧
        ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧, r.2 ≤ c.incarnation.send.max.val) :
    PlanOk c pl := by
  have son : ∀ o, output.segment_or_nothing o = ok (.Segment pl) → o = some pl :=
    fun _ ho => TcpEffect.segment_or_nothing_segment.mp ho
  have syn : ∀ f, output.Conn.plan_syn iR iM eR eM c f = ok (some pl) → PlanOk c pl := by
    intro f hs
    cases (TcpEffect.plan_syn_effect _ _ _ _ _ _ _).mp hs with
    | syn he =>
      exact Or.inl ⟨he.symm, Or.inl rfl⟩
    | ack _ hs =>
      exact plan_ack_ok iR iM eR eM c pl hs
  have handle_tx_tail : ∀ (c' : conn.Conn B E) (u mss ts_room : U64) (ep_holds : Bool)
      {out : output.Planned},
      mss.val ≤ c'.incarnation.agreed.send_mss.val → u.val ≤ unsentLength c' →
      TcpEffect.PlanNewTxTail iR iM eR eM c' u mss ts_room ep_holds out →
      out = .Segment pl → PlanOk c' pl := by
    intro c' u mss ts_room ep_holds out hmss_le left htail heq
    match htail with
    | .persist_probe (persistReached := b) (fits := fits) (persist_ok := hb)
        (persist_guard := hc) (fits_ok := hi0) (min_ok := hf) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      have hfv := TcpEffect.min64_val hf
      have hbt : b = true := by
        simp only [TcpEffect.planNewTxPersistGuard, Bool.and_eq_true] at hc
        exact hc.1.1.1.1.2
      by_cases hpos : fits > 0#u64
      · simp only [hpos, ↓reduceIte]
        rcases fits_val iR iM eR eM c' u mss _ hi0 with h1 | h0
        · have hm := fits_mss iR iM eR eM c' u mss _ hi0
          have hle := fits_le iR iM eR eM c' u mss _ hi0
          exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)⟩
        · exact Or.inl ⟨rfl, Or.inl (by dsimp only; omega)⟩
      · simp only [hpos, ↓reduceIte]
        have hmu : c'.incarnation.send.max = c'.incarnation.send.una := by
          simp only [TcpEffect.planNewTxPersistGuard, Bool.and_eq_true, decide_eq_true_eq] at hc
          exact hc.1.1.1.2
        have hmss0 : 0 < c'.incarnation.agreed.send_mss.val := by
          simp only [TcpEffect.planNewTxPersistGuard, Bool.and_eq_true, decide_eq_true_eq] at hc
          have hm : 0 < mss.val := hc.1.2
          omega
        exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨by simp, by rw [hb, hbt], hmu, hmss0⟩))⟩
    | .keep_alive (ka_guard := hc2) (ka_seq := hi) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      obtain ⟨h1, h2⟩ := sub_ok _ _ _ hi
      have one : (1#u64 : U64).val = 1 := rfl
      have hmu : c'.incarnation.send.max = c'.incarnation.send.una := by
        simp only [TcpEffect.planNewTxKeepAliveGuard, Bool.and_eq_true, decide_eq_true_eq] at hc2
        exact hc2.1.2
      refine Or.inr (Or.inr (Or.inr ⟨?_, rfl, hmu, rfl⟩))
      simp only; omega
    | .ack (ack_ok := ho) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact plan_ack_ok iR iM eR eM c' _ ho
    | .no_ack .. =>
      split at heq <;> cases heq
  have handle_tx : ∀ (c' : conn.Conn B E) (u : U64) (counted : Bool),
      c' = c → u.val ≤ unsentLength c' → output.Conn.plan_new_tx iR iM eR eM c' u counted = ok (.Segment pl) → PlanOk c pl := by
    intro c' u counted hceq left hs
    rcases hceq with rfl
    have hrun : ∀ {out : output.Planned},
        TcpEffect.PlanNewTxRun iR iM eR eM c' u counted out →
        out = .Segment pl → PlanOk c' pl := by
      intro out htx heq
      match htx with
      | .ecn_hold (ecn_ok := hecn) .. =>
        rw [heq] at hecn
        exact plan_ecn_hold_ok iR iM eR eM _ _ _ left hecn
      | .send (mss := mss) (text := text) (mss_ok := hmss) (text_run := htext) .. =>
        have e := output.Planned.Segment.inj heq; subst e
        have hmss_le := data_mss_cold_le iR iM eR eM c' mss hmss
        have htv : text.val = 0 ∨
            (c'.incarnation.send.next.val + text.val ≤
              c'.incarnation.send.una.val + min (TcpEffect.openWindow c'.incarnation.send) c'.incarnation.congestion.cwnd.val ∧
              text.val ≤ c'.incarnation.agreed.send_mss.val ∧ text.val ≤ unsentLength c') := by
          cases htext with
          | no_room => exact Or.inl rfl
          | direct _ hi0 hraw _ =>
            have hi0_v := sendable_pick_val iR iM eR eM c' counted u mss _ hi0
            have hle := sendable_pick_le iR iM eR eM c' counted u mss _ hi0
            have hraw_le := TcpEffect.min64_val hraw
            rcases hi0_v with h0 | ⟨h1, h2⟩
            · left; omega
            · by_cases hi0z : text.val = 0
              · exact Or.inl hi0z
              · exact Or.inr ⟨by omega, by omega, by omega⟩
          | sack_cwnd_full => exact Or.inl rfl
          | sack_capped _ hi0 hraw _ _ _ _ _ _ hcap =>
            have hi0_v := sendable_pick_val iR iM eR eM c' counted u mss _ hi0
            have hle := sendable_pick_le iR iM eR eM c' counted u mss _ hi0
            have hraw_le := TcpEffect.min64_val hraw
            have hcap_le := TcpEffect.min64_val hcap
            rcases hi0_v with h0 | ⟨h1, h2⟩
            · left; omega
            · by_cases hi0z : text.val = 0
              · exact Or.inl hi0z
              · exact Or.inr ⟨by omega, by omega, by omega⟩
        rcases htv with h0 | h1
        · exact Or.inl ⟨rfl, Or.inl h0⟩
        · exact Or.inl ⟨rfl, Or.inr (Or.inl h1)⟩
      | .zero_text (mss_ok := hmss) (tail_run := htail) .. =>
        exact handle_tx_tail c' u _ _ _ (data_mss_cold_le iR iM eR eM c' _ hmss) left htail heq
      | .held_by_ep (mss_ok := hmss) (tail_run := htail) .. =>
        exact handle_tx_tail c' u _ _ _ (data_mss_cold_le iR iM eR eM c' _ hmss) left htail heq
    exact hrun ((TcpEffect.plan_new_tx_effect iR iM eR eM c' u counted (.Segment pl)).mp hs) rfl
  have handle_text : ∀ (u t : U64), u.val ≤ unsentLength c →
      (t.val = 0 ∨ (c.incarnation.send.next.val + t.val ≤
        c.incarnation.send.una.val + min (TcpEffect.openWindow c.incarnation.send) c.incarnation.congestion.cwnd.val ∧
        t.val ≤ c.incarnation.agreed.send_mss.val ∧ t.val ≤ unsentLength c)) →
      output.Conn.plan_new_text iR iM eR eM c u t = ok (.Segment pl) → PlanOk c pl := by
    intro u t left htv hs
    have hrun : ∀ {out : output.Planned},
        TcpEffect.PlanNewTextRun iR iM eR eM c u t out →
        out = .Segment pl → PlanOk c pl := by
      intro out htxt heq
      match htxt with
      | .segment .. =>
        have e := output.Planned.Segment.inj heq; subst e
        rcases htv with h0 | h1
        · exact Or.inl ⟨rfl, Or.inl h0⟩
        · exact Or.inl ⟨rfl, Or.inr (Or.inl h1)⟩
      | .persist (persistReached := b) (fits := fits) (persist_ok := hb)
          (persist_guard := hc) (fits_ok := hf) .. =>
        have e := output.Planned.Segment.inj heq; subst e
        have hbt : b = true := by
          simp only [TcpEffect.planNewTextPersistGuard, Bool.and_eq_true] at hc
          exact hc.1.1.1
        by_cases hpos : fits > 0#u64
        · simp only [hpos, ↓reduceIte]
          rcases fits_val iR iM eR eM _ _ _ _ hf with h1 | h0
          · exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨h1, fits_mss iR iM eR eM _ _ _ _ hf,
              (fits_le iR iM eR eM _ _ _ _ hf).trans left⟩)⟩
          · exact Or.inl ⟨rfl, Or.inl h0⟩
        · simp only [hpos, ↓reduceIte]
          have hmu : c.incarnation.send.max = c.incarnation.send.una := by
            simp only [TcpEffect.planNewTextPersistGuard, Bool.and_eq_true, decide_eq_true_eq] at hc
            exact hc.1.1.2
          have hmss0 : 0 < c.incarnation.agreed.send_mss.val := by
            simp only [TcpEffect.planNewTextPersistGuard, Bool.and_eq_true, decide_eq_true_eq] at hc
            exact hc.2
          exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨by simp, by rw [hb, hbt], hmu, hmss0⟩))⟩
      | .keep_alive (ka_guard := hc2) (ka_seq := hi) .. =>
        have e := output.Planned.Segment.inj heq; subst e
        obtain ⟨h1, h2⟩ := sub_ok _ _ _ hi
        have one : (1#u64 : U64).val = 1 := rfl
        have hmu : c.incarnation.send.max = c.incarnation.send.una := by
          simp only [TcpEffect.planNewTextKeepAliveGuard, Bool.and_eq_true, decide_eq_true_eq] at hc2
          exact hc2.1.2
        refine Or.inr (Or.inr (Or.inr ⟨?_, rfl, hmu, rfl⟩))
        simp only; omega
      | .ack (ack_ok := ho) .. =>
        have e := output.Planned.Segment.inj heq; subst e
        exact plan_ack_ok iR iM eR eM c _ ho
      | .no_ack .. =>
        split at heq <;> cases heq
    exact hrun ((TcpEffect.plan_new_text_effect iR iM eR eM c u t (.Segment pl)).mp hs) rfl
  have handle_cold : ∀ (c' : conn.Conn B E) (u : U64),
      c' = c → u.val = unsentLength c' →
      output.Conn.plan_new_cold iR iM eR eM c' u = ok (.Segment pl) → PlanOk c pl := by
    intro c' u hceq huv hs
    rcases hceq with rfl
    match (TcpEffect.plan_new_cold_effect iR iM eR eM c' u (.Segment pl)).mp hs with
    | .limited_transmit (lt_ok := hlimited) =>
      exact (plan_limited_transmit_ok iR iM eR eM c' u pl huv hlimited).1
    | .initial (initial_ok := hinit) .. =>
      match (TcpEffect.plan_new_initial_effect iR iM eR eM c' u (.Segment pl)).mp hinit with
      | .cold_tx (tx_ok := htx) .. => exact handle_tx c' u true rfl huv.le htx
      | .hot_pos (counted_ok := ht1) (text_ok := htext) .. =>
        have hle := sendable_pick_le iR iM eR eM c' true u c'.incarnation.agreed.send_mss _ ht1
        exact handle_text u _ huv.le ((sendable_counted_val iR iM eR eM c' u c'.incarnation.agreed.send_mss _ ht1).imp_right
          fun h => ⟨h.1, h.2, hle.trans huv.le⟩) htext
      | .hot_zero (text_ok := htext) .. =>
        exact handle_text u 0#u64 huv.le (Or.inl rfl) htext
    | .tx (tx_ok := htx) .. => exact handle_tx c' u false rfl huv.le htx
  have nw : output.Conn.plan_no_resend iR iM eR eM c = ok (.Segment pl) → PlanOk c pl := by
    intro hs
    match (TcpEffect.plan_no_resend_effect iR iM eR eM c (.Segment pl)).mp hs with
    | .ack_only (ack_ok := ho) (seg_ok := hseg) .. =>
      have := son _ hseg; subst this
      exact plan_ack_ok iR iM eR eM _ _ ho
    | .cold (unsent := u) (unsent_ok := hunsent) (cold_ok := hcold) .. =>
      exact handle_cold _ u rfl (unsent_val iR iM eR eM _ u hunsent) hcold
    | .warm_zero (text_ok := htext) .. =>
      exact handle_text 0#u64 0#u64 (Nat.zero_le _) (Or.inl rfl) htext
    | .warm_pos (unsent := u) (unsent_ok := hunsent) (sendable_ok := ht1) (text_ok := htext) .. =>
      have left := (unsent_val iR iM eR eM _ u hunsent).le
      have hle := (sendable_unsent_bounds iR iM eR eM c u c.incarnation.agreed.send_mss _ ht1).2
      exact handle_text u _ left ((sendable_unsent_val iR iM eR eM c u c.incarnation.agreed.send_mss _ ht1).imp_right
        fun h => ⟨h.1, h.2, hle.trans left⟩) htext
  have opn : output.Conn.plan_open iR iM eR eM c = ok (.Segment pl) → PlanOk c pl := by
    intro hs
    match (TcpEffect.plan_open_effect iR iM eR eM c _).mp hs with
    | .syn (syn := planned) (seg := seg) .. =>
      have := son _ seg; subst this
      exact syn _ planned
    | .pathRetry (retry := retry) .. =>
      obtain ⟨_, _, aboveUna, mssBound, _, withinMax, _⟩ :=
        TcpLayerFlight.plan_path_retry_some_pure retry
      exact Or.inr (Or.inr (Or.inl ⟨aboveUna, by omega, mssBound, Or.inr withinMax⟩))
    | .pathRetryAck (ackOk := ack) .. => exact plan_ack_ok iR iM eR eM _ _ ack
    | .fresh (run := next) .. => exact nw next
    | .owed (run := hs) .. =>
      match (TcpEffect.plan_owed_effect iR iM eR eM c (.Segment pl)).mp hs with
      | .none (new_ok := hnew) .. => exact nw hnew
      | .direct (resend_some := ho) .. =>
        match (TcpEffect.plan_resend_effect iR iM eR eM c (some pl)).mp ho with
        | .lost (is_lost := hr) (lost_ok := hpl) =>
          obtain ⟨lw, hap, hin⟩ := hlost hr
          obtain ⟨a1, a2, a3⟩ :=
            TcpLayerSackRecovery.plan_lost_within iR iM eR eM lw c _ hpl hap hin
          simp only [conn.Conn.send, conn.Conn.agreed] at a1 a2 a3
          exact Or.inr (Or.inr (Or.inl ⟨a1, by omega, a3, Or.inr (by omega)⟩))
        | .first (first_ok := hp) .. =>
          obtain ⟨a1, a2, a3, a4⟩ := plan_first_ok iR iM eR eM _ _ hp
          exact Or.inr (Or.inr (Or.inl ⟨a1, a2, a3, a4⟩))
      | .held_ack (ack_some := ho1) .. =>
        exact plan_ack_ok iR iM eR eM _ _ ho1
  have syn_rcvd : output.Conn.plan_syn_received iR iM eR eM c = ok (.Segment pl) → PlanOk c pl := by
    intro hs
    cases (TcpEffect.plan_syn_received_effect iR iM eR eM c _).mp hs with
    | syn _ planned seg =>
      have := son _ seg; subst this
      exact syn _ planned
    | fin _ _ _ => exact Or.inl ⟨rfl, Or.inl rfl⟩
    | ack _ _ ack seg =>
      have := son _ seg; subst this
      exact plan_ack_ok iR iM eR eM c pl ack
  cases (TcpEffect.plan_effect iR iM eR eM c _).mp h with
  | ack _ ack seg =>
    have := son _ seg; subst this
    exact plan_ack_ok iR iM eR eM c pl ack
  | syn _ planned seg =>
    have := son _ seg; subst this
    exact syn _ planned
  | synReceived _ run => exact syn_rcvd run
  | opened _ run => exact opn run

end plan
end TcpLayerSegmentOut
