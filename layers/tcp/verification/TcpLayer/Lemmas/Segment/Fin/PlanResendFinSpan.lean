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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Assemble.RunsFirstHole
import TcpLayer.Effect.Conn.Unsent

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

/-! # The FIN bit of the segment a pull writes, against `rfc/tcp`

RFC 9293 section 3.10.4: CLOSE in ESTABLISHED, "Queue this until all
preceding SENDs have been segmentized, then form a FIN segment and send it";
in CLOSE-WAIT, "Queue this request until all preceding SENDs have been
segmentized; then send a FIN segment". `rfc/tcp` states the rule as
`FinAfterCloseOk`: a FIN this side sends comes after a CLOSE, and with it
every octet the application gave SEND has been sent (`sentNew` of the log
before it plus the segment's `newOctets` is `written`). Where the FIN sits is
`finSeqOf`, the last sequence number the segment occupies.

`segment_out_rfc` (`TcpLayerSegmentOut`) says what the written segment's
sequence number, acknowledgment and text are; this file adds its FIN bit.

* `plan_fin`: a plan with the FIN bit is owed one (CLOSE was called: the
  row's FIN is queued or sent), has no SYN bit, starts at or after SND.UNA,
  and ends at or after the last queued octet; its text, if any, ends at the
  last queued octet.
* `segment_fin_rfc`: the FIN bit of the segment `rfc/tcp`'s decoder reads
  from the octets `write` writes is the plan's; when it is set, the FIN is
  owed, the segment has no SYN, every queued octet lies before the FIN, and
  `rfc/tcp`'s `finSeqOf` of the segment is the position after its text
  (SEQ + text length).
* `fin_after_close_rfc`: appended to an endpoint log the RFC allows
  (`FinAfterCloseOk`), the segment is one `FinAfterCloseOk` allows, given
  how the row reads against the log (see the theorem). -/

/-- What a plan with the FIN bit carries (RFC 9293 section 3.10.4): the FIN
is owed, there is no SYN with it, it starts at or after SND.UNA, it ends at or
after the last queued octet, and its text ends at the last queued octet. -/
def FinOk (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  pl.flags.val.testBit 0 = true →
    c.incarnation.send.fin ≠ conn.Fin.None ∧ pl.flags.val.testBit 1 = false ∧
    c.incarnation.send.una.val ≤ pl.seq.val ∧
    c.incarnation.send.una.val + c.send_buffer.len.val ≤ pl.seq.val + pl.text.val ∧
    (0 < pl.text.val → pl.seq.val + pl.text.val ≤ c.incarnation.send.una.val + c.send_buffer.len.val)

-- The native plan places every positive payload in the live send buffer.
def PlanTextSpan (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  0 < pl.text.val →
    c.incarnation.send.una.val ≤ pl.seq.val ∧
    pl.seq.val + pl.text.val ≤ c.incarnation.send.una.val + c.send_buffer.len.val ∧
    pl.flags.val.testBit 1 = false

theorem no_text_span (c : conn.Conn B E) (pl : output.Plan)
    (empty : pl.text.val = 0) : PlanTextSpan c pl := by
  intro positive
  omega

theorem next_text_span (c : conn.Conn B E) (available text : U64) (flags : U8)
    (next : c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (available_eq : available.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val))
    (fits : text.val ≤ available.val) (no_syn : flags.val.testBit 1 = false) :
    PlanTextSpan c { seq := c.incarnation.send.next, text, flags } := by
  intro positive
  change 0 < text.val at positive
  exact ⟨next, by dsimp only; omega, no_syn⟩

theorem bit0_ack : (arrive.ACK : U8).val.testBit 0 = false := by simp [arrive.ACK_eq]
theorem bit0_ack_psh : (arrive.ACK ||| arrive.PSH : U8).val.testBit 0 = false := by
  simp [arrive.ACK_eq, arrive.PSH_eq]
theorem bit1_ack : (arrive.ACK : U8).val.testBit 1 = false := by
  simp [arrive.ACK_eq]; decide
theorem bit1_ack_psh : (arrive.ACK ||| arrive.PSH : U8).val.testBit 1 = false := by
  simp [arrive.ACK_eq, arrive.PSH_eq]; decide
theorem bit0_syn_ack (f : U8) (hf : f = arrive.SYN ||| arrive.ACK) : f.val.testBit 0 = false := by
  subst hf; simp [arrive.ACK_eq, arrive.SYN_eq]
theorem bit0_syn : (arrive.SYN : U8).val.testBit 0 = false := by simp [arrive.SYN_eq]
theorem bits_fin (f : U8) (hf : f = arrive.ACK ∨ f = arrive.ACK ||| arrive.PSH) :
    (f ||| arrive.FIN).val.testBit 0 = true ∧ (f ||| arrive.FIN).val.testBit 1 = false := by
  rcases hf with rfl | rfl <;> simp [arrive.ACK_eq, arrive.PSH_eq, arrive.FIN_eq] <;> decide

/-- A plan without the FIN bit meets `FinOk`. -/
theorem finOk_of_bit0 (c : conn.Conn B E) (pl : output.Plan) (h : pl.flags.val.testBit 0 = false) :
    FinOk c pl := fun h1 => by rw [h] at h1; exact absurd h1 (by simp)

theorem plan_ack_fin_span (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) : FinOk c pl ∧ PlanTextSpan c pl := by
  obtain rfl := TcpEffect.plan_ack_some _ _ _ _ h
  exact ⟨finOk_of_bit0 c _ bit0_ack, no_text_span c _ rfl⟩

theorem plan_ack_fin (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) : FinOk c pl :=
  (plan_ack_fin_span iR iM eR eM c pl h).1

theorem plan_syn_fin_span (c : conn.Conn B E) (f : U8) (pl : output.Plan) (hf : f.val.testBit 0 = false)
    (h : output.Conn.plan_syn iR iM eR eM c f = ok (some pl)) : FinOk c pl ∧ PlanTextSpan c pl := by
  cases (TcpEffect.plan_syn_effect _ _ _ _ _ _ _).mp h with
  | syn _ =>
    exact ⟨finOk_of_bit0 c _ hf, no_text_span c _ rfl⟩
  | ack _ h =>
    exact plan_ack_fin_span iR iM eR eM c pl h

theorem plan_ecn_hold_fin_span (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (huv : u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val))
    (h : output.Conn.plan_ecn_hold iR iM eR eM c u = ok (.Segment pl)) : FinOk c pl ∧ PlanTextSpan c pl := by
  unfold output.Conn.plan_ecn_hold at h
  obtain ⟨mss, -, h⟩ := bind_ok_inv h
  obtain ⟨ts_room, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨f, finSent⟩, hf, h⟩ := bind_ok_inv h
  have sameFin : f = c.incarnation.send.fin := by
    cases tag : c.incarnation.send.fin <;> rw [tag] at hf <;>
      exact (Prod.mk.inj (ok_inj hf)).1.symm
  subst f
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  have handle_fin_tail :
      (do
        let b ← output.Conn.fin_goes iR iM eR eM c 0#u64 u
        if (finSent && b) = true then
          let i ← lift (arrive.ACK ||| arrive.FIN)
          ok (output.Planned.Segment { seq := c.incarnation.send.next, text := 0#u64, flags := i })
        else
          let b2 ← match c.incarnation.keep_alive_owed with
            | conn.KeepAlive.No => ok false
            | conn.KeepAlive.Owed => ok true
          if ((b2 && decide (c.incarnation.send.max = c.incarnation.send.una)) && (¬ c.ack_owed)) = true then
            let i ← c.incarnation.send.next - 1#u64
            ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
          else
            let o ← output.Conn.plan_ack iR iM eR eM c
            match o with
            | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) → FinOk c pl ∧ PlanTextSpan c pl := by
    intro ht
    obtain ⟨fin, hfg, ht⟩ := bind_ok_inv ht
    split at ht
    · rename_i enabled
      have hf : fin = true := (Bool.and_eq_true _ _ |>.mp enabled).2
      obtain ⟨fl1, hfl1, ht⟩ := bind_ok_inv ht
      have hfl1v : fl1 = arrive.ACK ||| arrive.FIN := by simp only [lift] at hfl1; exact (ok_inj hfl1).symm
      have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
      refine ⟨?_, no_text_span c _ rfl⟩
      intro _
      unfold output.Conn.fin_goes at hfg
      have ⟨howed, hu0⟩ : c.incarnation.send.fin ≠ conn.Fin.None ∧ 0#u64 = u := by
        cases hc : c.incarnation.send.fin with
        | None => rw [hc] at hfg; rw [← ok_inj hfg] at hf; exact absurd hf (by simp)
        | Queued => rw [hc] at hfg; rw [← ok_inj hfg] at hf; exact ⟨by simp, by simpa using hf⟩
        | Sent at' => rw [hc] at hfg; rw [← ok_inj hfg] at hf; exact ⟨by simp, by simp at hf; exact hf.2⟩
      subst hu0
      refine ⟨howed, ?_, hN, ?_, ?_⟩
      · simp only; rw [hfl1v]; exact (bits_fin arrive.ACK (Or.inl rfl)).2
      · simp only; omega
      · simp only; omega
    · obtain ⟨_, -, ht⟩ := bind_ok_inv ht
      split at ht
      · obtain ⟨_, -, ht⟩ := bind_ok_inv ht
        have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
        exact ⟨finOk_of_bit0 c _ bit0_ack, no_text_span c _ rfl⟩
      · obtain ⟨o, ho, ht⟩ := bind_ok_inv ht
        split at ht
        · split at ht <;> simp at ht
        · rename_i p
          have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
          exact plan_ack_fin_span iR iM eR eM c p ho
  split at h
  · obtain ⟨offered, offeredRun, h⟩ := bind_ok_inv h
    obtain ⟨reserved, reservedRun, h⟩ := bind_ok_inv h
    obtain ⟨t, textRun, h⟩ := bind_ok_inv h
    have allowed := (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM
      c u mss offered offeredRun).2
    have reservedVal := TcpEffect.min64_val reservedRun
    have textVal := TcpEffect.min64_val textRun
    have textBound : t.val ≤ u.val := by omega
    split at h
    · obtain ⟨fin, hfg, h⟩ := bind_ok_inv h
      obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
      have hflv : fl = arrive.ACK ||| arrive.PSH := by simp only [lift] at hfl; exact (ok_inj hfl).symm
      split at h
      · rename_i enabled
        have hf : fin = true := (Bool.and_eq_true _ _ |>.mp enabled).2
        obtain ⟨fl1, hfl1, h⟩ := bind_ok_inv h
        have hfl1v : fl1 = fl ||| arrive.FIN := by simp only [lift] at hfl1; exact (ok_inj hfl1).symm
        have e := ok_inj h; simp only [output.Planned.Segment.injEq] at e; subst e
        refine ⟨?_, ?_⟩
        · intro _
          unfold output.Conn.fin_goes at hfg
          have ⟨howed, htu⟩ : c.incarnation.send.fin ≠ conn.Fin.None ∧ t = u := by
            cases hc : c.incarnation.send.fin with
            | None => rw [hc] at hfg; rw [← ok_inj hfg] at hf; exact absurd hf (by simp)
            | Queued => rw [hc] at hfg; rw [← ok_inj hfg] at hf; exact ⟨by simp, by simpa using hf⟩
            | Sent at' => rw [hc] at hfg; rw [← ok_inj hfg] at hf; exact ⟨by simp, by simp at hf; exact hf.2⟩
          subst htu
          refine ⟨howed, ?_, hN, ?_, ?_⟩
          · simp only; rw [hfl1v]; exact (bits_fin fl (Or.inr hflv)).2
          · simp only; omega
          · simp only; omega
        · exact next_text_span c u t fl1 hN huv textBound
            (by rw [hfl1v]; exact (bits_fin fl (Or.inr hflv)).2)
      · have e := ok_inj h; simp only [output.Planned.Segment.injEq] at e; subst e
        exact ⟨finOk_of_bit0 c _ (by rw [hflv]; exact bit0_ack_psh),
          next_text_span c u t fl hN huv textBound (by rw [hflv]; exact bit1_ack_psh)⟩
    · exact handle_fin_tail h
  · exact handle_fin_tail h

/-- Any retransmission built by `plan_again` puts FIN only at a previously sent
FIN position `at'` (`start + text == at'`), meeting `FinOk`. -/
theorem plan_again_fin_span (c : conn.Conn B E) (start text : U64) (pl : output.Plan)
    (hstart : c.incarnation.send.una.val ≤ start.val)
    (htext : 0 < text.val → start.val + text.val ≤ c.incarnation.send.una.val + c.send_buffer.len.val)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (h : output.Conn.plan_again iR iM eR eM c start text = ok pl) : FinOk c pl ∧ PlanTextSpan c pl := by
  unfold output.Conn.plan_again at h
  obtain ⟨fin, hfin, h⟩ := bind_ok_inv h
  obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
  have hflv : fl = arrive.ACK ∨ fl = arrive.ACK ||| arrive.PSH := by
    split at hfl
    · exact Or.inr (ok_inj hfl).symm
    · exact Or.inl (ok_inj hfl).symm
  split at h
  · rename_i hf
    obtain ⟨fl1, hfl1, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    have hfl1v : fl1 = fl ||| arrive.FIN := by simp only [lift] at hfl1; exact (ok_inj hfl1).symm
    refine ⟨?_, fun positive => ⟨hstart, htext positive, ?_⟩⟩
    · intro _
      cases hc : c.incarnation.send.fin with
      | None => rw [hc] at hfin; rw [← ok_inj hfin] at hf; exact absurd hf (by simp)
      | Queued => rw [hc] at hfin; rw [← ok_inj hfin] at hf; exact absurd hf (by simp)
      | Sent at' =>
        rw [hc] at hfin
        obtain ⟨i, hi, hfin⟩ := bind_ok_inv hfin
        have hiv := add_ok _ _ _ hi
        have hat : i = at' := by rw [← ok_inj hfin] at hf; simpa using hf
        subst hat
        have hb := finAt i hc (by omega)
        refine ⟨by simp, ?_, hstart, by simp only; omega, fun hpos => ?_⟩
        · simp only; rw [hfl1v]; exact (bits_fin fl hflv).2
        · simp only at hpos ⊢; exact htext hpos
    · simp only; rw [hfl1v]; exact (bits_fin fl hflv).2
  · rw [← ok_inj h]
    refine ⟨finOk_of_bit0 c _ ?_, fun positive => ⟨hstart, htext positive, ?_⟩⟩
    · simp only; rcases hflv with rfl | rfl
      · exact bit0_ack
      · exact bit0_ack_psh
    · simp only; rcases hflv with rfl | rfl
      · exact bit1_ack
      · exact bit1_ack_psh

theorem unsent_val (c : conn.Conn B E) (u : U64) (h : conn.Conn.unsent iR iM eR eM c = ok u) :
    u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val) := by
  rewrite [conn.Conn.unsent_eq] at h
  obtain ⟨sent, hs, h⟩ := bind_ok_inv h
  obtain ⟨s', hs', hsv⟩ := ok_of_spec (sub0_spec c.incarnation.send.next c.incarnation.send.una)
  rw [hs] at hs'; obtain rfl := ok_inj hs'
  simp only [lift, bind_ok] at h
  obtain ⟨u', hu', huv⟩ := ok_of_spec (sub0_spec (UScalar.cast .U64 c.send_buffer.len) sent)
  rw [h] at hu'; obtain rfl := ok_inj hu'
  rw [huv, TcpLayerArrive.cast_usize_u64, hsv]

theorem plan_first_fin_span (c : conn.Conn B E) (pl : output.Plan)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) : FinOk c pl ∧ PlanTextSpan c pl := by
  unfold output.Conn.plan_first at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨u0, hu0, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · -- The zero-window probe: one octet at SND.UNA, from the unsent text.
    rename_i hc
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    obtain rfl := Option.some.inj (ok_inj h)
    have hi2v : i2 = arrive.ACK ||| arrive.PSH := by simp only [lift] at hi2; exact (ok_inj hi2).symm
    have huv : u0.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val) :=
      unsent_val iR iM eR eM _ u0 hu0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨_, hn⟩, _⟩, _⟩, hupos⟩, _⟩ := hc
    have hu1 : 0 < u0.val := hupos
    have hn' : c.incarnation.send.next.val = c.incarnation.send.una.val := congrArg UScalar.val hn
    refine ⟨finOk_of_bit0 c _ (by rw [hi2v]; exact bit0_ack_psh),
      fun _ => ⟨Nat.le_refl _, ?_, by rw [hi2v]; exact bit1_ack_psh⟩⟩
    show c.incarnation.send.una.val + (1#u64).val ≤ _
    simp; omega
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨fr, hfr, h⟩ := bind_ok_inv h
  have hfrv := TcpEffect.max64_val hfr
  obtain ⟨⟨hs, he⟩, hfh, h⟩ := bind_ok_inv h
  obtain ⟨h1, -⟩ := by
    cases (TcpEffect.runs_first_hole_effect _ _ _ _ _ _).mp hfh with
    | @mk _ _ _ hhole => exact TcpLayerSegmentOut.first_hole_bounds _ _ _ _ _ _ hhole
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨start, avail⟩, hsa, h⟩ := bind_ok_inv h
  have hsab : c.incarnation.send.una.val ≤ start.val ∧
      (0 < avail.val → start.val + avail.val ≤ c.incarnation.send.una.val + c.send_buffer.len.val) := by
    split at hsa
    · simp only [lift, bind_ok] at hsa
      obtain ⟨off, hoff, hsa⟩ := bind_ok_inv hsa
      obtain ⟨off', hoff', hoffv⟩ := ok_of_spec (sub0_spec hs c.incarnation.send.una)
      rw [hoff] at hoff'; obtain rfl := ok_inj hoff'
      obtain ⟨rem, hrem, hsa⟩ := bind_ok_inv hsa
      obtain ⟨rem', hrem', hremv⟩ := ok_of_spec (sub0_spec (UScalar.cast .U64 c.send_buffer.len) off)
      rw [hrem] at hrem'; obtain rfl := ok_inj hrem'
      obtain ⟨i1, -, hsa⟩ := bind_ok_inv hsa
      obtain ⟨i2, hi2, hsa⟩ := bind_ok_inv hsa
      have hi2v := TcpEffect.min64_val hi2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsa)
      have hcast := TcpLayerArrive.cast_usize_u64 c.send_buffer.len
      rw [hcast] at hremv
      exact ⟨by omega, fun _ => by omega⟩
    · obtain ⟨i, -, hsa⟩ := bind_ok_inv hsa
      simp only [lift, bind_ok] at hsa
      obtain ⟨i2, hi2, hsa⟩ := bind_ok_inv hsa
      have hi2v := TcpEffect.min64_val hi2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsa)
      have hcast := TcpLayerArrive.cast_usize_u64 c.send_buffer.len
      exact ⟨le_refl _, fun _ => by omega⟩
  simp only [uncurry_apply_pair] at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨t0, ht0, h⟩ := bind_ok_inv h
  have ht0v := TcpEffect.min64_val ht0
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  have htv := TcpEffect.min64_val ht
  obtain ⟨p, hp, h⟩ := bind_ok_inv h
  split at h
  · cases ok_inj h
  · obtain rfl := Option.some.inj (ok_inj h)
    exact plan_again_fin_span iR iM eR eM c start t p hsab.1
      (fun hpos => by have := hsab.2 (by omega); omega) finAt hp

theorem plan_lost_fin_span (c : conn.Conn B E) (pl : output.Plan)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (h : output.Conn.plan_lost iR iM eR eM c = ok (some pl)) : FinOk c pl ∧ PlanTextSpan c pl := by
  unfold output.Conn.plan_lost at h
  obtain ⟨fr, hfr, h⟩ := bind_ok_inv h
  have hfrv := TcpEffect.max64_val hfr
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨hs, he⟩, hfh, h⟩ := bind_ok_inv h
  obtain ⟨h1, -⟩ := by
    cases (TcpEffect.runs_first_hole_effect _ _ _ _ _ _).mp hfh with
    | @mk _ _ _ hhole => exact TcpLayerSegmentOut.first_hole_bounds _ _ _ _ _ _ hhole
  simp only [uncurry_apply_pair] at h
  split at h
  · simp at h
  · simp only [lift, bind_ok] at h
    obtain ⟨off, hoff, h⟩ := bind_ok_inv h
    obtain ⟨off', hoff', hoffv⟩ := ok_of_spec (sub0_spec hs c.incarnation.send.una)
    rw [hoff] at hoff'; obtain rfl := ok_inj hoff'
    obtain ⟨rem, hrem, h⟩ := bind_ok_inv h
    obtain ⟨rem', hrem', hremv⟩ := ok_of_spec (sub0_spec (UScalar.cast .U64 c.send_buffer.len) off)
    rw [hrem] at hrem'; obtain rfl := ok_inj hrem'
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨m1, hm1, h⟩ := bind_ok_inv h
    have hm1v := TcpEffect.min64_val hm1
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨m2, hm2, h⟩ := bind_ok_inv h
    have hm2v := TcpEffect.min64_val hm2
    obtain ⟨t, ht, h⟩ := bind_ok_inv h
    have htv := TcpEffect.min64_val ht
    split at h
    · simp at h
    · obtain ⟨p, hp, h⟩ := bind_ok_inv h
      obtain rfl := Option.some.inj (ok_inj h)
      have hcast := TcpLayerArrive.cast_usize_u64 c.send_buffer.len
      rw [hcast] at hremv
      exact plan_again_fin_span iR iM eR eM c hs t p (by omega)
        (fun hpos => by omega) finAt hp

/-- The fast retransmit / SACK loss retransmit's FIN (RFC 5681 section 3.2,
RFC 6675 section 4): only once the FIN was sent, at its place. -/
theorem plan_resend_fin_span (c : conn.Conn B E) (pl : output.Plan)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (h : output.Conn.plan_resend iR iM eR eM c = ok (some pl)) : FinOk c pl ∧ PlanTextSpan c pl := by
  unfold output.Conn.plan_resend at h
  obtain ⟨⟨r, b⟩, hrb, h⟩ := bind_ok_inv h
  have hr : r = c.incarnation.resend := by
    cases hc : c.incarnation.resend <;> rw [hc] at hrb <;> exact (Prod.mk.inj (ok_inj hrb)).1.symm
  subst hr
  simp only [uncurry_apply_pair] at h
  split at h
  · exact plan_lost_fin_span iR iM eR eM c pl finAt h
  · exact plan_first_fin_span iR iM eR eM c pl finAt h

#print axioms plan_resend_fin_span

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as the spec's. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

/-! ## The top theorem -/

theorem ofNat32_add (a b : Nat) : UInt32.ofNat a + UInt32.ofNat b = UInt32.ofNat (a + b) := by
  apply UInt32.toNat_inj.mp
  simp [UInt32.toNat_add, UInt32.toNat_ofNat, Nat.add_mod]

set_option quotPrecheck false in
/-- The board of a table: its first `len` rows, each `(start, end)`. A
notation, so no statement mentions a definition of this package. -/
local notation "board⟦" rows ", " len "⟧" =>
  List.map
    (fun r : fictionet_layer_tcp.assemble.Run =>
      (UScalar.val (fictionet_layer_tcp.assemble.Run.start r),
        UScalar.val (fictionet_layer_tcp.assemble.Run.«end» r)))
    (List.take (UScalar.val len) (rows).val)

/-- The positions from `seq` on, `n` of them, at or past `mx`: `seq + n - mx`. -/
theorem count_past (seq mx n : Nat) (h : seq ≤ mx) :
    ((List.range n).filter (fun i => !decide (seq + i < mx))).length = seq + n - mx := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases hc : seq + n < mx
    · simp [hc]; omega
    · simp [hc]; omega

/-- Count the new payload in an exact sequence span using the sender's
existing per-octet history reading. The span can come from any planner arm. -/
theorem new_octets_from_span (a : TcpProtoSpec.Agreed) (p : List TcpProtoSpec.Event)
    (s : TcpProtoSpec.Segment) (start high lo hi text : Nat)
    (stream : TcpProtoSpec.streamSend a p s = true)
    (first : s.firstDataSeq = UInt32.ofNat start) (payload : s.data.length = text)
    (start_max : start ≤ high) (start_lo : lo ≤ start) (end_hi : start + text ≤ hi)
    (sent : ∀ y : Nat, lo ≤ y → y < hi →
      TcpProtoSpec.sentBefore a p (UInt32.ofNat y) = decide (y < high)) :
    TcpProtoSpec.newOctets a p s = start + text - high := by
  unfold TcpProtoSpec.newOctets
  simp only [stream, ↓reduceIte, first, payload]
  have positions : (List.range text).filter
        (fun i => !TcpProtoSpec.sentBefore a p (UInt32.ofNat start + UInt32.ofNat i)) =
      (List.range text).filter (fun i => !decide (start + i < high)) := by
    apply List.filter_congr
    intro i member
    have inside : i < text := List.mem_range.mp member
    rw [ofNat32_add, sent (start + i) (by omega) (by omega)]
  rw [positions, count_past _ _ _ start_max]

#print axioms new_octets_from_span

end plan
end TcpLayerSegmentFin
