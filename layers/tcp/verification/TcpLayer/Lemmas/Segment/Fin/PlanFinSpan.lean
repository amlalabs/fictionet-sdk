import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import TcpProtoSpec.Endpoint
import CodecMeaning.Copy
import RttProofs
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Effect.Output.PlanNew
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanNewTx
import TcpLayer.Effect.Output.PlanNewText
import TcpLayer.Effect.Output.FinGoes
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Lemmas.Flight.Query

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerSegmentFin

open TcpLayerAcceptable (sub0_spec ok_of_spec)
open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok)

section plan
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- New text, FIN, probe, keep-alive, or ACK (`plan_new`) meets `FinOk`. -/
theorem plan_new_fin_span (c : conn.Conn B E) (pl : output.Plan)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (h : output.Conn.plan_new iR iM eR eM c = ok (.Segment pl)) : FinOk c pl ∧ PlanTextSpan c pl := by
  have son : ∀ o, output.segment_or_nothing o = ok (.Segment pl) → o = some pl :=
    fun _ ho => TcpEffect.segment_or_nothing_segment.mp ho
  have handle_seg_flags : ∀ (u t : U64) (fg : Bool) (fl : U8),
      u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val) →
      t.val ≤ u.val →
      output.Conn.fin_goes iR iM eR eM c t u = ok fg →
      fl = (let base := if (t > 0#u64) && (t >= u) then arrive.ACK ||| arrive.PSH else arrive.ACK
        if fg then base ||| arrive.FIN else base) →
      FinOk c { seq := c.incarnation.send.next, text := t, flags := fl } ∧
        PlanTextSpan c { seq := c.incarnation.send.next, text := t, flags := fl } := by
    intro u t fg fl huv textBound hfg hfl
    set baseFl := if (t > 0#u64) && (t >= u) then arrive.ACK ||| arrive.PSH else arrive.ACK
    have hflv : baseFl = arrive.ACK ∨ baseFl = arrive.ACK ||| arrive.PSH := by
      dsimp only [baseFl]
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    cases fg with
    | true =>
      have hfl1v : fl = baseFl ||| arrive.FIN := by simpa [baseFl] using hfl
      rw [TcpEffect.fin_goes_eq] at hfg
      have hfgv := ok_inj hfg
      have ⟨howed, htu⟩ : c.incarnation.send.fin ≠ conn.Fin.None ∧ t = u := by
        cases hc : c.incarnation.send.fin with
        | None => simp [TcpEffect.finGoesValue, hc] at hfgv
        | Queued => simp [TcpEffect.finGoesValue, hc] at hfgv; exact ⟨by simp, hfgv.2.1⟩
        | Sent at' => simp [TcpEffect.finGoesValue, hc] at hfgv; exact ⟨by simp, hfgv.2.1⟩
      subst t
      refine ⟨?_, ?_⟩
      · intro _
        refine ⟨howed, ?_, hN, ?_, ?_⟩
        · simp only; rw [hfl1v]; exact (bits_fin baseFl hflv).2
        · simp only; omega
        · simp only; omega
      · exact next_text_span c u u fl hN huv textBound
          (by rw [hfl1v]; exact (bits_fin baseFl hflv).2)
    | false =>
      have hfl0v : fl = baseFl := by simpa [baseFl] using hfl
      rw [hfl0v]
      refine ⟨finOk_of_bit0 c _ ?_, next_text_span c u t baseFl hN huv textBound ?_⟩
      · simp only; rcases hflv with h | h <;> rw [h]
        · exact bit0_ack
        · exact bit0_ack_psh
      · rcases hflv with h | h <;> rw [h]
        · exact bit1_ack
        · exact bit1_ack_psh
  have handle_tx_tail : ∀ (u mss tsRoom : U64) (epHolds : Bool) (out : output.Planned),
      u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val) →
      TcpEffect.PlanNewTxTail iR iM eR eM c u mss tsRoom epHolds out →
      out = .Segment pl → FinOk c pl ∧ PlanTextSpan c pl := by
    intro u mss tsRoom epHolds out huv htail heq
    match htail with
    | .persist_probe (fits := fits) (persist_guard := hguard) (fits_ok := rawRun) (min_ok := textRun) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      have available : 0 < u.val := by
        simp only [TcpEffect.planNewTxPersistGuard, Bool.and_eq_true, decide_eq_true_eq] at hguard
        exact hguard.1.1.2
      have rawBound := (TcpLayerSegmentOut.fits_bounds iR iM eR eM c u mss _ rawRun).2.2
      have textVal := TcpEffect.min64_val textRun
      split
      · exact ⟨finOk_of_bit0 c _ bit0_ack_psh,
          next_text_span c u fits _ hN huv (by omega) bit1_ack_psh⟩
      · exact ⟨finOk_of_bit0 c _ bit0_ack_psh,
          next_text_span c u 1#u64 _ hN huv (by change 1 ≤ u.val; omega) bit1_ack_psh⟩
    | .keep_alive .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact ⟨finOk_of_bit0 c _ bit0_ack, no_text_span c _ rfl⟩
    | .ack (ack_ok := ho) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      obtain rfl := TcpEffect.plan_ack_some _ _ _ _ ho
      exact ⟨finOk_of_bit0 c _ bit0_ack, no_text_span c _ rfl⟩
    | .no_ack .. =>
      split at heq <;> cases heq
  have handle_tx : ∀ (c' : conn.Conn B E) (u : U64) (counted : Bool),
      c' = c → u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val) →
      output.Conn.plan_new_tx iR iM eR eM c' u counted = ok (.Segment pl) → FinOk c pl ∧ PlanTextSpan c pl := by
    intro c' u counted hceq huv hs
    rcases hceq with rfl
    have go : ∀ out, TcpEffect.PlanNewTxRun iR iM eR eM c' u counted out →
        out = .Segment pl → FinOk c' pl ∧ PlanTextSpan c' pl := by
      intro out run heq
      match run with
      | .ecn_hold (ecn_ok := hecn) .. =>
        rw [heq] at hecn
        exact plan_ecn_hold_fin_span iR iM eR eM _ _ _ hN huv hecn
      | .send (text := t) (fin := fg) (text_run := htext) (fin_ok := hfg) .. =>
        have e := output.Planned.Segment.inj heq; subst e
        have sendable_bound : ∀ {mss sendable : U64},
            (if counted then output.Conn.sendable_counted iR iM eR eM c' u mss
              else output.Conn.sendable_unsent iR iM eR eM c' u mss) = ok sendable →
            sendable.val ≤ u.val := by
          intro mss sendable sendableRun
          cases counted with
          | true =>
            simp only [↓reduceIte] at sendableRun
            obtain ⟨ordinary, ordinaryRun, comparison⟩ :=
              TcpLayerSegmentOut.sendable_counted_le iR iM eR eM _ u mss sendable sendableRun
            exact comparison.trans (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM
              _ u mss ordinary ordinaryRun).2
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at sendableRun
            exact (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM
              _ u mss sendable sendableRun).2
        have textBound : t.val ≤ u.val := by
          cases htext with
          | no_room _ => exact Nat.zero_le _
          | direct _ sendableRun rawRun _ =>
            have sb := sendable_bound sendableRun
            have rawVal := TcpEffect.min64_val rawRun
            omega
          | sack_cwnd_full _ _ _ _ _ _ _ _ _ => exact Nat.zero_le _
          | sack_capped _ sendableRun rawRun _ _ _ _ _ _ cappedRun =>
            have sb := sendable_bound sendableRun
            have rawVal := TcpEffect.min64_val rawRun
            have capVal := TcpEffect.min64_val cappedRun
            omega
        exact handle_seg_flags u t fg (TcpEffect.planNewTxFlags u t fg) huv textBound hfg rfl
      | .zero_text (tail_run := htail) .. =>
        exact handle_tx_tail u _ _ _ _ huv htail heq
      | .held_by_ep (tail_run := htail) .. =>
        exact handle_tx_tail u _ _ _ _ huv htail heq
    exact go _ ((TcpEffect.plan_new_tx_effect iR iM eR eM c' u counted _).mp hs) rfl
  have handle_text : ∀ (u t : U64),
      u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val) →
      t.val ≤ u.val →
      output.Conn.plan_new_text iR iM eR eM c u t = ok (.Segment pl) → FinOk c pl ∧ PlanTextSpan c pl := by
    intro u t huv textBound hs
    have go : ∀ out, TcpEffect.PlanNewTextRun iR iM eR eM c u t out →
        out = .Segment pl → FinOk c pl ∧ PlanTextSpan c pl := by
      intro out run heq
      match run with
      | .segment (fg := fg) (fin_ok := hfg) .. =>
        have e := output.Planned.Segment.inj heq; subst e
        exact handle_seg_flags u t fg (TcpEffect.planNewTextFlags u t fg) huv textBound hfg rfl
      | .persist (persist_guard := guard) (fits_ok := textRun) .. =>
        have e := output.Planned.Segment.inj heq; subst e
        have available : 0 < u.val := by
          simp only [TcpEffect.planNewTextPersistGuard, Bool.and_eq_true, decide_eq_true_eq] at guard
          obtain ⟨⟨_, available⟩, _⟩ := guard
          exact available
        have fits := (TcpLayerSegmentOut.fits_bounds iR iM eR eM c
          u c.incarnation.agreed.send_mss _ textRun).2.2
        split
        · exact ⟨finOk_of_bit0 c _ bit0_ack_psh,
            next_text_span c u _ _ hN huv fits bit1_ack_psh⟩
        · exact ⟨finOk_of_bit0 c _ bit0_ack_psh,
            next_text_span c u 1#u64 _ hN huv (by change 1 ≤ u.val; omega) bit1_ack_psh⟩
      | .keep_alive .. =>
        have e := output.Planned.Segment.inj heq; subst e
        exact ⟨finOk_of_bit0 c _ bit0_ack, no_text_span c _ rfl⟩
      | .ack (ack_ok := ho) .. =>
        have e := output.Planned.Segment.inj heq; subst e
        exact plan_ack_fin_span iR iM eR eM c _ ho
      | .no_ack .. =>
        split at heq <;> cases heq
    exact go _ ((TcpEffect.plan_new_text_effect iR iM eR eM c u t _).mp hs) rfl
  have handle_cold : ∀ (c' : conn.Conn B E) (u : U64),
      c' = c → u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val) →
      output.Conn.plan_new_cold iR iM eR eM c' u = ok (.Segment pl) → FinOk c pl ∧ PlanTextSpan c pl := by
    intro c' u hceq huv hs
    rcases hceq with rfl
    have go : ∀ out, TcpEffect.PlanNewColdRun iR iM eR eM c' u out →
        out = .Segment pl → FinOk c' pl ∧ PlanTextSpan c' pl := by
      intro out run heq
      match run with
      | .limited_transmit (lt_ok := hlimited) .. =>
        have e := output.Planned.Segment.inj heq; subst e
        obtain ⟨_, seq, flags, available⟩ :=
          TcpLayerSegmentOut.plan_limited_transmit_ok iR iM eR eM c' u _ huv hlimited
        refine ⟨finOk_of_bit0 _ _ (by rw [flags]; split <;> [exact bit0_ack_psh; exact bit0_ack]), ?_⟩
        intro positive
        rw [seq, flags]
        exact ⟨hN, by omega, by split <;> [exact bit1_ack_psh; exact bit1_ack]⟩
      | .initial (initial_ok := hs) .. =>
        rw [heq] at hs
        have goInit : ∀ out0, TcpEffect.PlanNewInitialRun iR iM eR eM c' u out0 →
            out0 = .Segment pl → FinOk c' pl ∧ PlanTextSpan c' pl := by
          intro out0 r0 heq0
          match r0 with
          | .cold_tx (tx_ok := htx) .. =>
            rw [heq0] at htx
            exact handle_tx c' u true rfl huv htx
          | .hot_pos (text := t) (counted_ok := amountRun) (text_ok := htxt) .. =>
            rw [heq0] at htxt
            obtain ⟨ordinary, ordinaryRun, comparison⟩ :=
              TcpLayerSegmentOut.sendable_counted_le iR iM eR eM c' u c'.incarnation.agreed.send_mss t amountRun
            have textBound := comparison.trans (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM
              c' u c'.incarnation.agreed.send_mss ordinary ordinaryRun).2
            exact handle_text u t huv textBound htxt
          | .hot_zero (text_ok := htxt) .. =>
            rw [heq0] at htxt
            exact handle_text u 0#u64 huv (Nat.zero_le _) htxt
        exact goInit _ ((TcpEffect.plan_new_initial_effect iR iM eR eM c' u _).mp hs) rfl
      | .tx (tx_ok := hs) .. =>
        rw [heq] at hs
        exact handle_tx c' u false rfl huv hs
    exact go _ ((TcpEffect.plan_new_cold_effect iR iM eR eM c' u _).mp hs) rfl
  have goNew : ∀ out, TcpEffect.PlanNewRun iR iM eR eM c out →
      out = .Segment pl → FinOk c pl ∧ PlanTextSpan c pl := by
    intro out run heq
    match run with
    | .ack_only (ack_ok := ho) (seg_ok := hs) .. =>
      rw [heq] at hs
      have := son _ hs; subst this
      exact plan_ack_fin_span iR iM eR eM _ _ ho
    | .cold (unsent := u) (unsent_ok := hu) (cold_ok := hs) .. =>
      rw [heq] at hs
      exact handle_cold _ u rfl (unsent_val iR iM eR eM c u hu) hs
    | .warm_zero (unsent_zero := hu) (text_ok := hs) .. =>
      rw [heq] at hs
      exact handle_text 0#u64 0#u64 (unsent_val iR iM eR eM c 0#u64 hu) (Nat.zero_le _) hs
    | .warm_pos (unsent := u) (text := t) (unsent_ok := hu) (sendable_ok := amountRun) (text_ok := hs) .. =>
      rw [heq] at hs
      have huv := unsent_val iR iM eR eM c u hu
      have textBound := (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM
        c u c.incarnation.agreed.send_mss t amountRun).2
      exact handle_text u t huv textBound hs
  exact goNew _ ((TcpEffect.plan_new_effect iR iM eR eM c _).mp h) rfl

/-- RFC 9293 section 3.10.4: a plan with the FIN bit is owed one and follows
every queued octet (`FinOk`). Hypotheses, each a layer invariant of every
reachable row: SND.UNA ≤ `send.next`, and the place of a sent FIN not yet
acknowledged follows every queued octet (the place it was first sent at,
by this theorem, and no SEND is taken after CLOSE). -/
theorem plan_fin_span (c : conn.Conn B E) (pl : output.Plan)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) : FinOk c pl ∧ PlanTextSpan c pl := by
  have son : ∀ o, output.segment_or_nothing o = ok (.Segment pl) → o = some pl :=
    fun _ ho => TcpEffect.segment_or_nothing_segment.mp ho
  have opn : output.Conn.plan_open iR iM eR eM c = ok (.Segment pl) → FinOk c pl ∧ PlanTextSpan c pl := by
    intro hs
    cases (TcpEffect.plan_open_effect iR iM eR eM c _).mp hs with
    | syn _ ho hs =>
      have := son _ hs; subst this
      exact plan_syn_fin_span iR iM eR eM c _ pl (bit0_syn_ack _ rfl) ho
    | fresh _ _ _ hs => exact plan_new_fin_span iR iM eR eM c pl hN hs
    | pathRetry _ _ _ hpr _ =>
      obtain ⟨_, _, aboveUna, _, _, _, payload⟩ := TcpLayerFlight.plan_path_retry_some_pure hpr
      cases payload with
      | @data fin raw positive again planned =>
        obtain ⟨_, _, _, _, _, heldText, _, _, _⟩ := TcpLayerFlight.plan_path_retry_retry_bounds hpr positive
        obtain ⟨rawFin, rawSpan⟩ := plan_again_fin_span iR iM eR eM c pl.seq pl.text raw
          aboveUna (fun _ => by omega) finAt again
        subst pl
        cases fin with
        | some => exact ⟨rawFin, rawSpan⟩
        | none =>
          have cleared : ((~~~ arrive.FIN : U8).val.testBit 0) = false := by
            rw [arrive.FIN_eq]
            decide
          have preserved : ((~~~ arrive.FIN : U8).val.testBit 1) = true := by
            rw [arrive.FIN_eq]
            decide
          refine ⟨finOk_of_bit0 c _ ?_, fun hasText => ?_⟩
          · change ((raw.flags &&& ~~~ arrive.FIN).val.testBit 0) = false
            rw [UScalar.val_and, Nat.testBit_and, cleared, Bool.and_false]
          · obtain ⟨lower, upper, noSyn⟩ := rawSpan hasText
            refine ⟨lower, upper, ?_⟩
            change ((raw.flags &&& ~~~ arrive.FIN).val.testBit 1) = false
            rw [UScalar.val_and, Nat.testBit_and, noSyn, preserved, Bool.false_and]
      | fin _ _ sent empty flags _ _ _ =>
        refine ⟨fun _ => ⟨?_, ?_, aboveUna, ?_, ?_⟩, no_text_span c _ (by rw [empty]; rfl)⟩
        · rw [sent]; intro impossible; cases impossible
        · rw [flags]; exact (bits_fin _ (Or.inl rfl)).2
        · have bound := finAt pl.seq sent aboveUna
          rw [empty]
          exact bound
        · rw [empty]; exact fun positive => (Nat.lt_irrefl 0 positive).elim
    | pathRetryAck _ _ _ _ _ ho =>
      exact plan_ack_fin_span iR iM eR eM c pl ho
    | owed _ _ hs =>
      have goOwed : ∀ out, TcpEffect.PlanOwedRun iR iM eR eM c out →
          out = .Segment pl → FinOk c pl ∧ PlanTextSpan c pl := by
        intro out run heq
        match run with
        | .none (new_ok := hn) .. =>
          rw [heq] at hn
          exact plan_new_fin_span iR iM eR eM c pl hN hn
        | .direct (resend_some := ho) .. =>
          have e := output.Planned.Segment.inj heq; subst e
          exact plan_resend_fin_span iR iM eR eM _ _ finAt ho
        | .held .. => cases heq
        | .held_ack (ack_some := ho1) .. =>
          have e := output.Planned.Segment.inj heq; subst e
          exact plan_ack_fin_span iR iM eR eM _ _ ho1
      exact goOwed _ ((TcpEffect.plan_owed_effect iR iM eR eM c _).mp hs) rfl
  have syn_rcvd : output.Conn.plan_syn_received iR iM eR eM c = ok (.Segment pl) → FinOk c pl ∧ PlanTextSpan c pl := by
    intro hs
    cases (TcpEffect.plan_syn_received_effect iR iM eR eM c _).mp hs with
    | syn _ ho hs =>
      have := son _ hs; subst this
      exact plan_syn_fin_span iR iM eR eM c _ pl (bit0_syn_ack _ rfl) ho
    | fin _ hfinq hlen0 =>
      refine ⟨?_, no_text_span c _ rfl⟩
      intro _
      refine ⟨by rw [hfinq]; simp, ?_, hN, ?_, by simp⟩
      · simp [arrive.FIN_eq, arrive.ACK_eq]; decide
      · have hlenv : c.send_buffer.len.val = 0 := by rw [hlen0]; rfl
        simp [hlenv]; omega
    | ack _ _ ho hs =>
      have := son _ hs; subst this
      exact plan_ack_fin_span iR iM eR eM c _ ho
  cases (TcpEffect.plan_effect iR iM eR eM c _).mp h with
  | ack _ ho hs =>
    have := son _ hs; subst this
    exact plan_ack_fin_span iR iM eR eM c _ ho
  | syn _ ho hs =>
    have := son _ hs; subst this
    exact plan_syn_fin_span iR iM eR eM c _ pl bit0_syn ho
  | synReceived _ run => exact syn_rcvd run
  | opened _ run => exact opn run

end plan

end TcpLayerSegmentFin

#print axioms TcpLayerSegmentFin.plan_fin_span
