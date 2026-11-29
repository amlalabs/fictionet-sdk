import TcpLayerSegmentOut
import TcpLayerUser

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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerSegmentFin

open TcpLayerAcceptable (sub0_spec ok_of_spec)
open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok min64_val)

section plan
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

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

private theorem no_text_span (c : conn.Conn B E) (pl : output.Plan)
    (empty : pl.text.val = 0) : PlanTextSpan c pl := by
  intro positive
  omega

private theorem next_text_span (c : conn.Conn B E) (available text : U64) (flags : U8)
    (next : c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (available_eq : available.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val))
    (fits : text.val ≤ available.val) (no_syn : flags.val.testBit 1 = false) :
    PlanTextSpan c { seq := c.incarnation.send.next, text, flags } := by
  intro positive
  change 0 < text.val at positive
  exact ⟨next, by dsimp only; omega, no_syn⟩

theorem bit0_ack : (arrive.ACK : U8).val.testBit 0 = false := by simp [arrive.ACK]
theorem bit0_ack_psh : (arrive.ACK ||| arrive.PSH : U8).val.testBit 0 = false := by
  simp [arrive.ACK, arrive.PSH]
private theorem bit1_ack : (arrive.ACK : U8).val.testBit 1 = false := by
  simp [arrive.ACK]; decide
private theorem bit1_ack_psh : (arrive.ACK ||| arrive.PSH : U8).val.testBit 1 = false := by
  simp [arrive.ACK, arrive.PSH]; decide
theorem bit0_syn_ack (f : U8) (hf : f = arrive.SYN ||| arrive.ACK) : f.val.testBit 0 = false := by
  subst hf; simp [arrive.ACK, arrive.SYN]
theorem bit0_syn : (arrive.SYN : U8).val.testBit 0 = false := by simp [arrive.SYN]
theorem bits_fin (f : U8) (hf : f = arrive.ACK ∨ f = arrive.ACK ||| arrive.PSH) :
    (f ||| arrive.FIN).val.testBit 0 = true ∧ (f ||| arrive.FIN).val.testBit 1 = false := by
  rcases hf with rfl | rfl <;> simp [arrive.ACK, arrive.PSH, arrive.FIN] <;> decide

/-- A plan without the FIN bit meets `FinOk`. -/
theorem finOk_of_bit0 (c : conn.Conn B E) (pl : output.Plan) (h : pl.flags.val.testBit 0 = false) :
    FinOk c pl := fun h1 => by rw [h] at h1; exact absurd h1 (by simp)

private theorem plan_ack_fin_span (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) : FinOk c pl ∧ PlanTextSpan c pl := by
  unfold output.Conn.plan_ack at h
  obtain ⟨b, -, h⟩ := bind_ok_inv h
  split at h
  · obtain rfl := Option.some.inj (ok_inj h); exact ⟨finOk_of_bit0 c _ bit0_ack, no_text_span c _ rfl⟩
  · simp at h

theorem plan_ack_fin (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) : FinOk c pl :=
  (plan_ack_fin_span iR iM eR eM c pl h).1

private theorem plan_syn_fin_span (c : conn.Conn B E) (f : U8) (pl : output.Plan) (hf : f.val.testBit 0 = false)
    (h : output.Conn.plan_syn iR iM eR eM c f = ok (some pl)) : FinOk c pl ∧ PlanTextSpan c pl := by
  unfold output.Conn.plan_syn at h
  split at h
  · obtain rfl := Option.some.inj (ok_inj h); exact ⟨finOk_of_bit0 c _ hf, no_text_span c _ rfl⟩
  · exact plan_ack_fin_span iR iM eR eM c pl h

theorem plan_syn_fin (c : conn.Conn B E) (f : U8) (pl : output.Plan) (hf : f.val.testBit 0 = false)
    (h : output.Conn.plan_syn iR iM eR eM c f = ok (some pl)) : FinOk c pl :=
  (plan_syn_fin_span iR iM eR eM c f pl hf h).1

private theorem plan_ecn_hold_fin_span (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (huv : u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val))
    (h : output.Conn.plan_ecn_hold iR iM eR eM c u = ok (.Segment pl)) : FinOk c pl ∧ PlanTextSpan c pl := by
  rw [TcpLayerSegmentOut.plan_ecn_hold_eq] at h
  obtain ⟨mss, -, h⟩ := bind_ok_inv h
  obtain ⟨ts_room, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  have handle_fin_tail :
      (do
        let b ← output.Conn.fin_goes iR iM eR eM c 0#u64 u
        if (TcpLayerSegmentOut.finSent c && b) = true then
          let i ← lift (arrive.ACK ||| arrive.FIN)
          ok (output.Planned.Segment { seq := c.incarnation.send.next, text := 0#u64, flags := i })
        else
          let b1 ← seq.reached c.timers.persist c.now
          if (((((decide (c.incarnation.send.window = 0#u64) && b1) &&
              decide (c.incarnation.send.max = c.incarnation.send.una)) && decide (u > 0#u64)) &&
              decide (mss > 0#u64)) && decide (ts_room > 0#u64)) = true then
            let i ← output.Conn.fits iR iM eR eM c u mss
            let fits ← seq.min64 i ts_room
            let i1 ← lift (arrive.ACK ||| arrive.PSH)
            if fits > 0#u64 then
              ok (output.Planned.Segment { seq := c.incarnation.send.next, text := fits, flags := i1 })
            else
              ok (output.Planned.Segment { seq := c.incarnation.send.next, text := 1#u64, flags := i1 })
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
    · rename_i hf
      replace hf := ((Bool.and_eq_true _ _).mp hf).2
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
      · rename_i guard
        have available : 0 < u.val := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at guard
          exact guard.1.1.2
        obtain ⟨raw, rawRun, ht⟩ := bind_ok_inv ht
        obtain ⟨text, textRun, ht⟩ := bind_ok_inv ht
        have rawBound := (TcpLayerSegmentOut.fits_bounds iR iM eR eM c u mss raw rawRun).2.2
        have textVal := min64_val _ _ _ textRun
        obtain ⟨i1, hi1, ht⟩ := bind_ok_inv ht
        have hi1v : i1 = arrive.ACK ||| arrive.PSH := by simp only [lift] at hi1; exact (ok_inj hi1).symm
        split at ht
        · obtain rfl := output.Planned.Segment.inj (ok_inj ht)
          exact ⟨finOk_of_bit0 c _ (by rw [hi1v]; exact bit0_ack_psh),
            next_text_span c u text i1 hN huv (by omega) (by rw [hi1v]; exact bit1_ack_psh)⟩
        · obtain rfl := output.Planned.Segment.inj (ok_inj ht)
          exact ⟨finOk_of_bit0 c _ (by rw [hi1v]; exact bit0_ack_psh),
            next_text_span c u 1#u64 i1 hN huv (by change 1 ≤ u.val; omega)
              (by rw [hi1v]; exact bit1_ack_psh)⟩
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
    have reservedVal := min64_val _ _ _ reservedRun
    have textVal := min64_val _ _ _ textRun
    have textBound : t.val ≤ u.val := by omega
    split at h
    · obtain ⟨fin, hfg, h⟩ := bind_ok_inv h
      obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
      have hflv : fl = arrive.ACK ||| arrive.PSH := by simp only [lift] at hfl; exact (ok_inj hfl).symm
      split at h
      · rename_i hf
        replace hf := ((Bool.and_eq_true _ _).mp hf).2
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

theorem plan_ecn_hold_fin (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (huv : u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val))
    (h : output.Conn.plan_ecn_hold iR iM eR eM c u = ok (.Segment pl)) : FinOk c pl :=
  (plan_ecn_hold_fin_span iR iM eR eM c u pl hN huv h).1

/-- Any retransmission built by `plan_again` puts FIN only at a previously sent
FIN position `at'` (`start + text == at'`), meeting `FinOk`. -/
private theorem plan_again_fin_span (c : conn.Conn B E) (start text : U64) (pl : output.Plan)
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

theorem plan_again_fin (c : conn.Conn B E) (start text : U64) (pl : output.Plan)
    (hstart : c.incarnation.send.una.val ≤ start.val)
    (htext : 0 < text.val → start.val + text.val ≤ c.incarnation.send.una.val + c.send_buffer.len.val)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (h : output.Conn.plan_again iR iM eR eM c start text = ok pl) : FinOk c pl :=
  (plan_again_fin_span iR iM eR eM c start text pl hstart htext finAt h).1

theorem unsent_val (c : conn.Conn B E) (u : U64) (h : conn.Conn.unsent iR iM eR eM c = ok u) :
    u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val) := by
  unfold conn.Conn.unsent at h
  obtain ⟨sent, hs, h⟩ := bind_ok_inv h
  obtain ⟨s', hs', hsv⟩ := ok_of_spec (sub0_spec c.incarnation.send.next c.incarnation.send.una)
  rw [hs] at hs'; obtain rfl := ok_inj hs'
  simp only [lift, bind_ok] at h
  obtain ⟨u', hu', huv⟩ := ok_of_spec (sub0_spec (UScalar.cast .U64 c.send_buffer.len) sent)
  rw [h] at hu'; obtain rfl := ok_inj hu'
  rw [huv, TcpLayerArrive.cast_usize_u64, hsv]

private theorem plan_first_fin_span (c : conn.Conn B E) (pl : output.Plan)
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
  have hfrv := TcpLayerSegmentOut.max64_val _ _ _ hfr
  obtain ⟨⟨hs, he⟩, hfh, h⟩ := bind_ok_inv h
  unfold assemble.Runs.first_hole at hfh
  obtain ⟨rows, -, hfh⟩ := bind_ok_inv hfh
  obtain ⟨h1, -⟩ := TcpLayerSegmentOut.first_hole_bounds _ _ _ _ _ _ hfh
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
      have hi2v := min64_val _ _ _ hi2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsa)
      have hcast := TcpLayerArrive.cast_usize_u64 c.send_buffer.len
      rw [hcast] at hremv
      exact ⟨by omega, fun _ => by omega⟩
    · obtain ⟨i, -, hsa⟩ := bind_ok_inv hsa
      simp only [lift, bind_ok] at hsa
      obtain ⟨i2, hi2, hsa⟩ := bind_ok_inv hsa
      have hi2v := min64_val _ _ _ hi2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsa)
      have hcast := TcpLayerArrive.cast_usize_u64 c.send_buffer.len
      exact ⟨le_refl _, fun _ => by omega⟩
  simp only [uncurry_apply_pair] at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨t0, ht0, h⟩ := bind_ok_inv h
  have ht0v := min64_val _ _ _ ht0
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  have htv := min64_val _ _ _ ht
  obtain ⟨p, hp, h⟩ := bind_ok_inv h
  split at h
  · cases ok_inj h
  · obtain rfl := Option.some.inj (ok_inj h)
    exact plan_again_fin_span iR iM eR eM c start t p hsab.1
      (fun hpos => by have := hsab.2 (by omega); omega) finAt hp

theorem plan_first_fin (c : conn.Conn B E) (pl : output.Plan)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) : FinOk c pl :=
  (plan_first_fin_span iR iM eR eM c pl finAt h).1

private theorem plan_lost_fin_span (c : conn.Conn B E) (pl : output.Plan)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (h : output.Conn.plan_lost iR iM eR eM c = ok (some pl)) : FinOk c pl ∧ PlanTextSpan c pl := by
  unfold output.Conn.plan_lost at h
  obtain ⟨fr, hfr, h⟩ := bind_ok_inv h
  have hfrv := TcpLayerSegmentOut.max64_val _ _ _ hfr
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨hs, he⟩, hfh, h⟩ := bind_ok_inv h
  unfold assemble.Runs.first_hole at hfh
  obtain ⟨rows, -, hfh⟩ := bind_ok_inv hfh
  obtain ⟨h1, -⟩ := TcpLayerSegmentOut.first_hole_bounds _ _ _ _ _ _ hfh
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
    have hm1v := min64_val _ _ _ hm1
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨m2, hm2, h⟩ := bind_ok_inv h
    have hm2v := min64_val _ _ _ hm2
    obtain ⟨t, ht, h⟩ := bind_ok_inv h
    have htv := min64_val _ _ _ ht
    split at h
    · simp at h
    · obtain ⟨p, hp, h⟩ := bind_ok_inv h
      obtain rfl := Option.some.inj (ok_inj h)
      have hcast := TcpLayerArrive.cast_usize_u64 c.send_buffer.len
      rw [hcast] at hremv
      exact plan_again_fin_span iR iM eR eM c hs t p (by omega)
        (fun hpos => by omega) finAt hp

theorem plan_lost_fin (c : conn.Conn B E) (pl : output.Plan)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (h : output.Conn.plan_lost iR iM eR eM c = ok (some pl)) : FinOk c pl :=
  (plan_lost_fin_span iR iM eR eM c pl finAt h).1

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

theorem plan_resend_fin (c : conn.Conn B E) (pl : output.Plan)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (h : output.Conn.plan_resend iR iM eR eM c = ok (some pl)) : FinOk c pl :=
  (plan_resend_fin_span iR iM eR eM c pl finAt h).1

/-- New text, FIN, probe, keep-alive, or ACK (`plan_new`) meets `FinOk`. -/
private theorem plan_new_fin_span (c : conn.Conn B E) (pl : output.Plan)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (h : output.Conn.plan_new iR iM eR eM c = ok (.Segment pl)) : FinOk c pl ∧ PlanTextSpan c pl := by
  have son : ∀ o, output.segment_or_nothing o = ok (.Segment pl) → o = some pl := by
    intro o ho
    unfold output.segment_or_nothing at ho
    split at ho
    · simp at ho
    · have := ok_inj ho; simp only [output.Planned.Segment.injEq] at this; rw [this]
  have ite_ok : ∀ {α : Type} {P : Prop} {p : Prop} [Decidable p] {a b : Result α} {r : α},
      (if p then a else b) = ok r → (a = ok r → P) → (b = ok r → P) → P := by
    intro α P p _ a b r h ha hb
    split at h
    · exact ha h
    · exact hb h
  have handle_tx : ∀ (c' : conn.Conn B E) (u : U64) (counted : Bool),
      c' = c → u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val) →
      output.Conn.plan_new_tx iR iM eR eM c' u counted = ok (.Segment pl) → FinOk c pl ∧ PlanTextSpan c pl := by
    intro c' u counted hceq huv hs
    rcases hceq with rfl
    unfold output.Conn.plan_new_tx at hs
    apply ite_ok hs
    · intro hs; exact plan_ecn_hold_fin_span iR iM eR eM _ _ _ hN huv hs
    · intro hs
      obtain ⟨mss, -, hs⟩ := bind_ok_inv hs
      obtain ⟨ts_room, -, hs⟩ := bind_ok_inv hs
      obtain ⟨⟨r, in_fast⟩, hr, hs⟩ := bind_ok_inv hs
      have hr_eq : r = c'.incarnation.congestion.recovery := by
        cases hx : c'.incarnation.congestion.recovery <;> rw [hx] at hr <;> exact (Prod.mk.inj (ok_inj hr)).1.symm
      subst hr_eq
      simp only [uncurry_apply_pair] at hs
      obtain ⟨hold, -, hs⟩ := bind_ok_inv hs
      have handle_tail : ∀ (c1 : conn.Conn B E),
          c1.incarnation.send = c'.incarnation.send →
          (do
            let b ← seq.reached c'.timers.persist c'.now
            if ((((((¬ (in_fast && hold)) && b) &&
                (c'.incarnation.send.max = c'.incarnation.send.una)) &&
                (u > 0#u64)) && (mss > 0#u64)) && (ts_room > 0#u64)) then
              let i0 ← output.Conn.fits iR iM eR eM c1 u mss
              let fits ← seq.min64 i0 ts_room
              let i ← lift (arrive.ACK ||| arrive.PSH)
              if fits > 0#u64 then
                ok (output.Planned.Segment { seq := c1.incarnation.send.next, text := fits, flags := i })
              else
                ok (output.Planned.Segment { seq := c1.incarnation.send.next, text := 1#u64, flags := i })
            else
              let b1 ← match c'.incarnation.keep_alive_owed with
                | conn.KeepAlive.No => ok false
                | conn.KeepAlive.Owed => ok true
              if (b1 && (c1.incarnation.send.max = c1.incarnation.send.una)) && (¬ c1.ack_owed) then
                let i ← c1.incarnation.send.next - 1#u64
                ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
              else
                let o ← output.Conn.plan_ack iR iM eR eM c1
                match o with
                | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
                | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) → FinOk c' pl ∧ PlanTextSpan c' pl := by
        intro c1 sameSend ht
        have nextEq : c1.incarnation.send.next = c'.incarnation.send.next := by rw [sameSend]
        obtain ⟨b, -, ht⟩ := bind_ok_inv ht
        split at ht
        · rename_i guard
          have available : 0 < u.val := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at guard
            exact guard.1.1.2
          obtain ⟨raw, rawRun, ht⟩ := bind_ok_inv ht
          obtain ⟨text, textRun, ht⟩ := bind_ok_inv ht
          have rawBound := (TcpLayerSegmentOut.fits_bounds iR iM eR eM c1 u mss raw rawRun).2.2
          have textVal := min64_val _ _ _ textRun
          obtain ⟨flag, flagRun, ht⟩ := bind_ok_inv ht
          have flagEq : flag = arrive.ACK ||| arrive.PSH := by
            simp only [lift] at flagRun; exact (ok_inj flagRun).symm
          split at ht
          · obtain rfl := output.Planned.Segment.inj (ok_inj ht)
            rw [nextEq, flagEq]
            exact ⟨finOk_of_bit0 c' _ bit0_ack_psh,
              next_text_span c' u text _ hN huv (by omega) bit1_ack_psh⟩
          · obtain rfl := output.Planned.Segment.inj (ok_inj ht)
            rw [nextEq, flagEq]
            exact ⟨finOk_of_bit0 c' _ bit0_ack_psh,
              next_text_span c' u 1#u64 _ hN huv (by change 1 ≤ u.val; omega) bit1_ack_psh⟩
        · obtain ⟨_, -, ht⟩ := bind_ok_inv ht
          split at ht
          · obtain ⟨_, -, ht⟩ := bind_ok_inv ht
            have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
            exact ⟨finOk_of_bit0 c' _ bit0_ack, no_text_span c' _ rfl⟩
          · obtain ⟨o, ho, ht⟩ := bind_ok_inv ht
            split at ht
            · split at ht <;> simp at ht
            · rename_i p
              have e := ok_inj ht; simp only [output.Planned.Segment.injEq] at e; subst e
              unfold output.Conn.plan_ack at ho
              obtain ⟨_, -, ho⟩ := bind_ok_inv ho
              split at ho
              · obtain rfl := Option.some.inj (ok_inj ho)
                exact ⟨finOk_of_bit0 c' _ bit0_ack, no_text_span c' _ rfl⟩
              · simp at ho
      split at hs
      · obtain ⟨⟨s, r1, t⟩, htext, hs⟩ := bind_ok_inv hs
        have ⟨hs_eq, textBound⟩ : s = c'.incarnation.send ∧ t.val ≤ u.val := by
          split at htext
          · obtain ⟨sendable, sendableRun, htext⟩ := bind_ok_inv htext
            have sendableBound : sendable.val ≤ u.val := by
              split at sendableRun
              · obtain ⟨ordinary, ordinaryRun, comparison⟩ :=
                  TcpLayerSegmentOut.sendable_counted_le iR iM eR eM _ u mss sendable sendableRun
                exact comparison.trans (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM
                  _ u mss ordinary ordinaryRun).2
              · exact (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM
                  _ u mss sendable sendableRun).2
            obtain ⟨raw, rawRun, htext⟩ := bind_ok_inv htext
            have rawVal := min64_val _ _ _ rawRun
            obtain ⟨⟨_, _⟩, -, htext⟩ := bind_ok_inv htext
            simp only [uncurry_apply_pair] at htext
            obtain ⟨⟨s1, actual⟩, hsi, htext⟩ := bind_ok_inv htext
            have ⟨sendEq, amountBound⟩ : s1 = c'.incarnation.send ∧ actual.val ≤ u.val := by
              split at hsi
              · obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                simp only [lift, bind_ok] at hsi
                obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                obtain ⟨_, _, hsi⟩ := bind_ok_inv hsi
                obtain ⟨amount, amountRun, hsi⟩ := bind_ok_inv hsi
                have amountBound : amount.val ≤ u.val := by
                  split at amountRun
                  · rw [← ok_inj amountRun]
                    exact Nat.zero_le _
                  · have amountVal := min64_val _ _ _ amountRun
                    omega
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsi)
                exact ⟨rfl, amountBound⟩
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsi)
                exact ⟨rfl, by omega⟩
            simp only [uncurry_apply_pair] at htext
            have written := ok_inj htext
            simp only [Prod.mk.injEq] at written
            obtain ⟨rfl, rfl, rfl⟩ := written
            exact ⟨sendEq, amountBound⟩
          · have written := ok_inj htext
            simp only [Prod.mk.injEq] at written
            obtain ⟨rfl, rfl, rfl⟩ := written
            exact ⟨rfl, Nat.zero_le _⟩
        subst hs_eq
        simp only [uncurry_apply_pair] at hs
        obtain ⟨fin, hfg, hs⟩ := bind_ok_inv hs
        split at hs
        · obtain ⟨fl, hfl, hs⟩ := bind_ok_inv hs
          have hflv : fl = arrive.ACK ∨ fl = arrive.ACK ||| arrive.PSH := by
            split at hfl
            · exact Or.inr (ok_inj hfl).symm
            · exact Or.inl (ok_inj hfl).symm
          split at hs
          · rename_i hf
            obtain ⟨fl1, hfl1, hs⟩ := bind_ok_inv hs
            have hfl1v : fl1 = fl ||| arrive.FIN := by
              simp only [lift] at hfl1; exact (ok_inj hfl1).symm
            have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
            refine ⟨?_, ?_⟩
            · intro _
              unfold output.Conn.fin_goes at hfg
              have ⟨howed, htu⟩ : c'.incarnation.send.fin ≠ conn.Fin.None ∧ t = u := by
                cases hc : c'.incarnation.send.fin with
                | None => rw [hc] at hfg; rw [← ok_inj hfg] at hf; exact absurd hf (by simp)
                | Queued =>
                  rw [hc] at hfg; rw [← ok_inj hfg] at hf
                  exact ⟨by simp, by simpa using hf⟩
                | Sent at' =>
                  rw [hc] at hfg; rw [← ok_inj hfg] at hf
                  exact ⟨by simp, by simp at hf; exact hf.2⟩
              subst htu
              refine ⟨howed, ?_, hN, ?_, ?_⟩
              · simp only; rw [hfl1v]; exact (bits_fin fl hflv).2
              · simp only; omega
              · simp only; omega
            · exact next_text_span c' u t fl1 hN huv textBound
                (by rw [hfl1v]; exact (bits_fin fl hflv).2)
          · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
            refine ⟨finOk_of_bit0 c' _ ?_, next_text_span c' u t fl hN huv textBound ?_⟩
            · simp only; rcases hflv with rfl | rfl
              · exact bit0_ack
              · exact bit0_ack_psh
            · rcases hflv with rfl | rfl
              · exact bit1_ack
              · exact bit1_ack_psh
        · exact handle_tail { c' with incarnation.congestion := { c'.incarnation.congestion with recovery := c'.incarnation.congestion.recovery, repair := r1 } } rfl hs
      · exact handle_tail { c' with incarnation.congestion := { c'.incarnation.congestion with recovery := c'.incarnation.congestion.recovery } } rfl hs
  have handle_text : ∀ (u t : U64),
      u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val) →
      t.val ≤ u.val →
      output.Conn.plan_new_text iR iM eR eM c u t = ok (.Segment pl) → FinOk c pl ∧ PlanTextSpan c pl := by
    intro u t huv textBound hs
    unfold output.Conn.plan_new_text at hs
    obtain ⟨fin, hfg, hs⟩ := bind_ok_inv hs
    split at hs
    · obtain ⟨fl, hfl, hs⟩ := bind_ok_inv hs
      have hflv : fl = arrive.ACK ∨ fl = arrive.ACK ||| arrive.PSH := by
        split at hfl
        · exact Or.inr (ok_inj hfl).symm
        · exact Or.inl (ok_inj hfl).symm
      split at hs
      · rename_i hf
        obtain ⟨fl1, hfl1, hs⟩ := bind_ok_inv hs
        have hfl1v : fl1 = fl ||| arrive.FIN := by simp only [lift] at hfl1; exact (ok_inj hfl1).symm
        have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
        refine ⟨?_, ?_⟩
        · intro _
          unfold output.Conn.fin_goes at hfg
          have ⟨howed, htu⟩ : c.incarnation.send.fin ≠ conn.Fin.None ∧ t = u := by
            cases hc : c.incarnation.send.fin with
            | None => rw [hc] at hfg; rw [← ok_inj hfg] at hf; exact absurd hf (by simp)
            | Queued =>
              rw [hc] at hfg; rw [← ok_inj hfg] at hf
              exact ⟨by simp, by simpa using hf⟩
            | Sent at' =>
              rw [hc] at hfg; rw [← ok_inj hfg] at hf
              exact ⟨by simp, by simp at hf; exact hf.2⟩
          subst htu
          refine ⟨howed, ?_, hN, ?_, ?_⟩
          · simp only; rw [hfl1v]; exact (bits_fin fl hflv).2
          · simp only; omega
          · simp only; omega
        · exact next_text_span c u t fl1 hN huv textBound
            (by rw [hfl1v]; exact (bits_fin fl hflv).2)
      · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
        refine ⟨finOk_of_bit0 c _ ?_, next_text_span c u t fl hN huv textBound ?_⟩
        · simp only; rcases hflv with rfl | rfl
          · exact bit0_ack
          · exact bit0_ack_psh
        · rcases hflv with rfl | rfl
          · exact bit1_ack
          · exact bit1_ack_psh
    · obtain ⟨_, _, hs⟩ := bind_ok_inv hs
      split at hs
      · rename_i guard
        have available : 0 < u.val := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at guard
          exact guard.1.2
        obtain ⟨text, textRun, hs⟩ := bind_ok_inv hs
        have fits := (TcpLayerSegmentOut.fits_bounds iR iM eR eM c
          u c.incarnation.agreed.send_mss text textRun).2.2
        obtain ⟨flag, flagRun, hs⟩ := bind_ok_inv hs
        have flagEq : flag = arrive.ACK ||| arrive.PSH := by
          simp only [lift] at flagRun; exact (ok_inj flagRun).symm
        split at hs
        · obtain rfl := output.Planned.Segment.inj (ok_inj hs)
          rw [flagEq]
          exact ⟨finOk_of_bit0 c _ bit0_ack_psh,
            next_text_span c u text _ hN huv fits bit1_ack_psh⟩
        · obtain rfl := output.Planned.Segment.inj (ok_inj hs)
          rw [flagEq]
          exact ⟨finOk_of_bit0 c _ bit0_ack_psh,
            next_text_span c u 1#u64 _ hN huv (by change 1 ≤ u.val; omega) bit1_ack_psh⟩
      · obtain ⟨_, _, hs⟩ := bind_ok_inv hs
        split at hs
        · obtain ⟨_, _, hs⟩ := bind_ok_inv hs
          obtain rfl := output.Planned.Segment.inj (ok_inj hs)
          exact ⟨finOk_of_bit0 c _ bit0_ack, no_text_span c _ rfl⟩
        · obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
          split at hs
          · split at hs <;> simp at hs
          · rename_i p
            obtain rfl := output.Planned.Segment.inj (ok_inj hs)
            exact plan_ack_fin_span iR iM eR eM c p ho
  have handle_fast : ∀ (c' : conn.Conn B E) (u : U64),
      c' = c → u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val) →
      (do
        let (a, text) ←
          if u > 0#u64 then do
            let text1 ← output.Conn.sendable_unsent iR iM eR eM c' u c.incarnation.agreed.send_mss
            ok (c.incarnation.agreed, text1)
          else ok (c.incarnation.agreed, 0#u64)
        output.Conn.plan_new_text iR iM eR eM { c' with incarnation.agreed := a } u text) = ok (.Segment pl) → FinOk c pl ∧ PlanTextSpan c pl := by
    intro c' u hceq huv hs
    rcases hceq with rfl
    obtain ⟨⟨a, t⟩, hat, hs⟩ := bind_ok_inv hs
    simp only [uncurry_apply_pair] at hs
    have ⟨ha, textBound⟩ : a = c'.incarnation.agreed ∧ t.val ≤ u.val := by
      split at hat
      · obtain ⟨amount, amountRun, hat⟩ := bind_ok_inv hat
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
        exact ⟨rfl, (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM
          c' u c'.incarnation.agreed.send_mss amount amountRun).2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
        exact ⟨rfl, Nat.zero_le _⟩
    subst ha
    exact handle_text u t huv textBound hs
  have handle_cold : ∀ (c' : conn.Conn B E) (u : U64),
      c' = c → u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val) →
      output.Conn.plan_new_cold iR iM eR eM c' u = ok (.Segment pl) → FinOk c pl ∧ PlanTextSpan c pl := by
    intro c' u hceq huv hs
    rcases hceq with rfl
    unfold output.Conn.plan_new_cold at hs
    obtain ⟨limited, hlimited, hs⟩ := bind_ok_inv hs
    cases limited with
    | some p =>
      have hplan := ok_inj hs
      simp only [output.Planned.Segment.injEq] at hplan
      subst p
      obtain ⟨_, seq, flags, available⟩ :=
        TcpLayerSegmentOut.plan_limited_transmit_ok iR iM eR eM c' u pl hlimited
      refine ⟨finOk_of_bit0 _ _ (by rw [flags]; exact bit0_ack_psh), ?_⟩
      intro positive
      rw [seq, flags]
      exact ⟨hN, by omega, bit1_ack_psh⟩
    | none =>
      obtain ⟨_, -, hs⟩ := bind_ok_inv hs
      apply ite_ok hs
      · intro hs
        unfold output.Conn.plan_new_initial at hs
        obtain ⟨_, -, hs⟩ := bind_ok_inv hs
        apply ite_ok hs
        · intro hs; exact handle_tx c' u true rfl huv hs
        · intro hs
          obtain ⟨⟨a, t⟩, hat, hs⟩ := bind_ok_inv hs
          simp only [uncurry_apply_pair] at hs
          have ⟨ha, textBound⟩ : a = c'.incarnation.agreed ∧ t.val ≤ u.val := by
            split at hat
            · obtain ⟨amount, amountRun, hat⟩ := bind_ok_inv hat
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
              obtain ⟨ordinary, ordinaryRun, comparison⟩ :=
                TcpLayerSegmentOut.sendable_counted_le iR iM eR eM c' u c'.incarnation.agreed.send_mss amount amountRun
              exact ⟨rfl, comparison.trans (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM
                c' u c'.incarnation.agreed.send_mss ordinary ordinaryRun).2⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
              exact ⟨rfl, Nat.zero_le _⟩
          subst ha
          exact handle_text u t huv textBound hs
      · intro hs; exact handle_tx c' u false rfl huv hs
  unfold output.Conn.plan_new at h
  obtain ⟨u, hu, h⟩ := bind_ok_inv h
  have huv : u.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val) :=
    unsent_val iR iM eR eM c u hu
  apply ite_ok h
  · intro hs
    obtain ⟨⟨f, b1⟩, hfb, hs⟩ := bind_ok_inv hs
    have hf : f = c.incarnation.send.fin := by
      cases hc : c.incarnation.send.fin <;> rw [hc] at hfb <;> exact (Prod.mk.inj (ok_inj hfb)).1.symm
    subst hf
    simp only [uncurry_apply_pair] at hs
    obtain ⟨⟨owed, b2⟩, hob, hs⟩ := bind_ok_inv hs
    have ho : owed = c.incarnation.keep_alive_owed := by
      cases hc : c.incarnation.keep_alive_owed <;> rw [hc] at hob <;> exact (Prod.mk.inj (ok_inj hob)).1.symm
    subst ho
    simp only [uncurry_apply_pair] at hs
    apply ite_ok hs
    · intro hs
      obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
      have := son o hs; subst this
      have hf := plan_ack_fin_span iR iM eR eM _ _ ho
      simpa using hf
    · intro hs
      obtain ⟨_, -, hs⟩ := bind_ok_inv hs
      obtain ⟨_, -, hs⟩ := bind_ok_inv hs
      obtain ⟨_, -, hs⟩ := bind_ok_inv hs
      apply ite_ok hs
      · intro hs; exact handle_cold _ u rfl huv hs
      · intro hs; exact handle_fast _ u rfl huv hs
  · intro hs
    obtain ⟨_, -, hs⟩ := bind_ok_inv hs
    obtain ⟨_, -, hs⟩ := bind_ok_inv hs
    obtain ⟨_, -, hs⟩ := bind_ok_inv hs
    apply ite_ok hs
    · intro hs; exact handle_cold _ u rfl huv hs
    · intro hs; exact handle_fast _ u rfl huv hs

theorem plan_new_fin (c : conn.Conn B E) (pl : output.Plan)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (h : output.Conn.plan_new iR iM eR eM c = ok (.Segment pl)) : FinOk c pl :=
  (plan_new_fin_span iR iM eR eM c pl hN h).1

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
  have son : ∀ o, output.segment_or_nothing o = ok (.Segment pl) → o = some pl := by
    intro o ho
    unfold output.segment_or_nothing at ho
    split at ho
    · simp at ho
    · have := ok_inj ho; simp only [output.Planned.Segment.injEq] at this; rw [this]
  have opn : output.Conn.plan_open iR iM eR eM c = ok (.Segment pl) → FinOk c pl ∧ PlanTextSpan c pl := by
    intro hs
    unfold output.Conn.plan_open at hs
    split at hs
    · obtain ⟨i, hi, hs⟩ := bind_ok_inv hs
      obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
      have := son o hs; subst this
      exact plan_syn_fin_span iR iM eR eM c i pl (bit0_syn_ack i (by simp only [lift] at hi; exact (ok_inj hi).symm)) ho
    · obtain ⟨⟨r, b⟩, hrb, hs⟩ := bind_ok_inv hs
      have hr : r = c.incarnation.resend := by
        cases hc : c.incarnation.resend <;> rw [hc] at hrb <;> exact (Prod.mk.inj (ok_inj hrb)).1.symm
      subst hr
      simp only [uncurry_apply_pair] at hs
      split at hs
      · have hf := plan_new_fin_span iR iM eR eM _ pl (by simpa using hN) hs
        simpa using hf
      · unfold output.Conn.plan_owed at hs
        obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
        cases o with
        | none =>
          have hf := plan_new_fin_span iR iM eR eM _ pl (by simpa using hN) hs
          simpa using hf
        | some p =>
          obtain ⟨_, -, hs⟩ := bind_ok_inv hs
          split at hs
          · obtain ⟨o1, ho1, hs⟩ := bind_ok_inv hs
            cases o1 with
            | none => cases ok_inj hs
            | some a =>
              have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
              have hf := plan_ack_fin_span iR iM eR eM _ _ ho1
              simpa using hf
          · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
            have hf := plan_resend_fin_span iR iM eR eM _ p (by simpa using finAt) ho
            simpa using hf
  have syn_rcvd : output.Conn.plan_syn_received iR iM eR eM c = ok (.Segment pl) → FinOk c pl ∧ PlanTextSpan c pl := by
    intro hs
    unfold output.Conn.plan_syn_received at hs
    split at hs
    · obtain ⟨i, hi, hs⟩ := bind_ok_inv hs
      obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
      have := son o hs; subst this
      exact plan_syn_fin_span iR iM eR eM c i pl
        (bit0_syn_ack i (by simp only [lift] at hi; exact (ok_inj hi).symm)) ho
    · obtain ⟨⟨f, b⟩, hfb, hs⟩ := bind_ok_inv hs
      have hfb_eq : f = c.incarnation.send.fin ∧ (b = true → c.incarnation.send.fin = conn.Fin.Queued) := by
        cases hc : c.incarnation.send.fin <;> rw [hc] at hfb <;>
          obtain ⟨h1, h2⟩ := Prod.mk.inj (ok_inj hfb) <;>
          exact ⟨h1.symm, fun hb => by subst h2; first | rfl | cases hb⟩
      rcases hfb_eq with ⟨hf, hbq⟩
      subst hf
      simp only [uncurry_apply_pair] at hs
      split at hs
      · rename_i hb
        have hfinq : c.incarnation.send.fin = conn.Fin.Queued := hbq hb
        split at hs
        · rename_i hlen0
          obtain ⟨i, hi, hs⟩ := bind_ok_inv hs
          have hpl := output.Planned.Segment.inj (ok_inj hs)
          subst hpl
          have hi_eq : i = arrive.FIN ||| arrive.ACK := by
            simp only [lift] at hi; exact (ok_inj hi).symm
          refine ⟨?_, no_text_span c _ rfl⟩
          intro _
          refine ⟨by rw [hfinq]; simp, ?_, hN, ?_, by simp⟩
          · rw [hi_eq]; simp [arrive.FIN, arrive.ACK]; decide
          · have hlenv : c.send_buffer.len.val = 0 := by rw [hlen0]; rfl
            simp [hlenv]; omega
        · obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
          have := son o hs; subst this
          exact plan_ack_fin_span iR iM eR eM c pl ho
      · obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
        have := son o hs; subst this
        exact plan_ack_fin_span iR iM eR eM c pl ho
  unfold output.Conn.plan at h
  split at h
  all_goals first
    | exact opn h
    | exact syn_rcvd h
    | (obtain ⟨o, ho, h⟩ := bind_ok_inv h
       have := son o h; subst this
       first
         | exact plan_ack_fin_span iR iM eR eM c pl ho
         | exact plan_syn_fin_span iR iM eR eM c _ pl bit0_syn ho)

theorem plan_fin (c : conn.Conn B E) (pl : output.Plan)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) : FinOk c pl :=
  (plan_fin_span iR iM eR eM c pl hN finAt h).1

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

/-- RFC 9293 section 3.10.4 (the FIN "after all preceding SENDs have been
segmentized") as `rfc/tcp` places a FIN (`finSeqOf`): for the segment `plan`
chooses, `build` builds and `write` writes (the steps `Tcp::choose` and
`Tcp::write_chosen` take), the segment `rfc/tcp`'s decoder reads from the
octets written has the FIN bit exactly when the plan has it; and when it has
it, the FIN is owed (the row's FIN is queued or sent: CLOSE was called), the
segment has no SYN, it starts at or after SND.UNA, every octet the row holds
queued lies before the FIN, the segment's text (if any) ends at the last
queued octet, and the FIN's sequence number (`finSeqOf`) is the position after
the text: SEQ + the text's length.

Hypotheses, each a layer invariant of every reachable row: those of
`segment_out_rfc`, and the place of a sent FIN not yet acknowledged follows
every queued octet (the first FIN goes there by this theorem; no SEND is
taken after CLOSE). -/
theorem segment_fin_rfc (c : conn.Conn B E) (pl : output.Plan)
    (b : output.Built) (out out' : Slice U8)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.next.val) (hX : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hN2 : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ 1073741826)
    (hW : c.incarnation.send.window.val ≤ 1073741824)
    (hsum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const c.ends.network = ok pc ∧
      c.tx_base_sum.val = pc.val + c.ends.local_port.val + c.ends.remote_port.val)
    (hml : fictionet_proto_tcp.segment.max_segment_len c.ends.network = ok c.tx_max_len)
    (hbuf : ∃ st, iR.as_ref c.send_buffer.storage = ok st)
    (hlost : c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧ ∧
        ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧, r.2 ≤ c.incarnation.send.max.val)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (hplan : output.Conn.plan iR iM eR eM c = ok (.Segment pl))
    (hbuild : output.Conn.build iR iM eR eM c pl = ok (some b))
    (hw : output.Conn.write iR iM eR eM c b out = ok (true, out')) :
    ∀ s : TcpProtoSpec.Segment, TcpProtoSpec.decode net⟦c.ends.network⟧ ⟪out'.val⟫ = .ok s →
      s.header.flags.fin = pl.flags.val.testBit 0 ∧
      (s.header.flags.fin = true →
        c.incarnation.send.fin ≠ conn.Fin.None ∧ s.header.flags.syn = false ∧
        c.incarnation.send.una.val ≤ pl.seq.val ∧
        c.incarnation.send.una.val + c.send_buffer.len.val ≤ pl.seq.val + pl.text.val ∧
        (0 < pl.text.val → pl.seq.val + pl.text.val ≤ c.incarnation.send.una.val + c.send_buffer.len.val) ∧
        s.header.seq = UInt32.ofNat pl.seq.val ∧ s.data.length = pl.text.val ∧
        TcpProtoSpec.finSeqOf s = UInt32.ofNat (pl.seq.val + pl.text.val)) := by
  intro s hs
  obtain ⟨s1, hs1, hseq, -, -, hlen, -⟩ :=
    TcpLayerSegmentOut.segment_out_rfc iR iM eR eM c pl b out out' hN hX hN2 hW hsum hml hbuf hlost
      hplan hbuild hw
  have e1 : s = s1 := by
    have h' := hs.symm.trans hs1
    injection h'
  subst e1
  have hpo := TcpLayerSegmentOut.plan_ok iR iM eR eM c pl hplan hlost
  have hbp := TcpLayerSegmentOut.build_facts iR iM eR eM c pl b hbuild
  have hpow : 4294967296 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have htlt := (TcpLayerSegmentOut.PlanOk.native_bounds c pl hpo hN hX hN2 hW).2.1
  have hmax : 4294967295 ≤ Usize.max := by
    rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
  obtain ⟨-, s2, -, -, hencs, -, -, -, hsyn, hfin, -, -⟩ := TcpLayerSegmentOut.write_facts iR iM eR eM c b out out'
    (by rw [hbp, Nat.mod_eq_of_lt (by omega)]; omega) hsum hml hbuf hw
  have e2 : TcpProtoSpec.WireRoundTrip.sent net⟦c.ends.network⟧ s2 = s := by
    have h' := hencs.1.symm.trans hs
    injection h'
  have hfl : s.header.flags = s2.header.flags := by
    rw [← e2]; simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]
  simp only [TcpProtoSpec.Flags.ofNat] at hfin hsyn
  rw [hbp] at hfin hsyn
  have hfin' : s.header.flags.fin = pl.flags.val.testBit 0 := by rw [hfl, hfin]
  refine ⟨hfin', fun hf => ?_⟩
  rw [hfin'] at hf
  obtain ⟨h1, h2, h3, h4, h5⟩ := plan_fin iR iM eR eM c pl hN finAt hplan hf
  have hsyn' : s.header.flags.syn = false := by rw [hfl, hsyn, h2]
  refine ⟨h1, hsyn', h3, h4, h5, hseq, hlen, ?_⟩
  unfold TcpProtoSpec.finSeqOf TcpProtoSpec.Segment.segLen
  rw [hsyn', hfin', hf, hseq, hlen]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.add_sub_cancel]
  exact ofNat32_add _ _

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

/-- RFC 9293 section 3.10.4 as `rfc/tcp` states it (`FinAfterCloseOk`): a FIN
this side sends comes after the application's CLOSE, and with it every octet
the application gave SEND has been sent. The segment the row writes (as in
`segment_fin_rfc`), entered in an endpoint log the RFC allows, leaves the log
one `FinAfterCloseOk` allows.

The row is read against the log, each reading a fact of every reachable row
and its log: the row's FIN is queued or sent only once the log has the CLOSE
(`finR`, as `TcpLayerUser.calls_rfc` reads it); a queued octet's position was
sent before exactly when it lies below the highest position sent
(`send.max`, `sentR`); and the octets the application gave SEND are those
sent as new data plus those queued at or past `send.max` (`writtenR`). -/
theorem fin_after_close_rfc {M : Type} (c : conn.Conn B E) (pl : output.Plan)
    (b : output.Built) (out out' : Slice U8)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.next.val) (hX : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hN2 : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ 1073741826)
    (hW : c.incarnation.send.window.val ≤ 1073741824)
    (hsum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const c.ends.network = ok pc ∧
      c.tx_base_sum.val = pc.val + c.ends.local_port.val + c.ends.remote_port.val)
    (hml : fictionet_proto_tcp.segment.max_segment_len c.ends.network = ok c.tx_max_len)
    (hbuf : ∃ st, iR.as_ref c.send_buffer.storage = ok st)
    (hlost : c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧ ∧
        ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧, r.2 ≤ c.incarnation.send.max.val)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (hplan : output.Conn.plan iR iM eR eM c = ok (.Segment pl))
    (hbuild : output.Conn.build iR iM eR eM c pl = ok (some b))
    (hw : output.Conn.write iR iM eR eM c b out = ok (true, out'))
    (a : TcpProtoSpec.Agreed) (tr : List (TcpProtoSpec.Entry M))
    (x : TcpProtoSpec.Tx) (m : TcpProtoSpec.SendMore)
    (hx : TcpProtoSpec.decode net⟦c.ends.network⟧ ⟪out'.val⟫ = .ok x.seg)
    (prior : TcpProtoSpec.FinAfterCloseOk a tr)
    (finR : c.incarnation.send.fin ≠ conn.Fin.None → List.any tr TcpProtoSpec.Entry.closeCall = true)
    (sentR : ∀ y : Nat, c.incarnation.send.una.val ≤ y →
      y < min (c.incarnation.send.una.val + c.send_buffer.len.val) (c.incarnation.send.una.val + 2147483648) →
      TcpProtoSpec.sentBefore a (TcpProtoSpec.proj tr) (UInt32.ofNat y) = decide (y < c.incarnation.send.max.val))
    (writtenR : TcpProtoSpec.written tr =
      TcpProtoSpec.sentNew a tr + (c.incarnation.send.una.val + c.send_buffer.len.val - c.incarnation.send.max.val)) :
    TcpProtoSpec.FinAfterCloseOk a (tr ++ [TcpProtoSpec.Entry.sent x m]) := by
  unfold TcpProtoSpec.FinAfterCloseOk
  rw [TcpLayerUser.forall_snoc]
  refine ⟨prior, ?_⟩
  simp only
  intro hfin hrst
  obtain ⟨-, hrow⟩ := segment_fin_rfc iR iM eR eM c pl b out out' hN hX hN2 hW hsum hml hbuf hlost finAt
    hplan hbuild hw x.seg hx
  obtain ⟨howed, hsyn, hus, hend, htext, hseq, hlen, -⟩ := hrow hfin
  have hpo := TcpLayerSegmentOut.plan_ok iR iM eR eM c pl hplan hlost
  have hsq := (TcpLayerSegmentOut.PlanOk.native_bounds c pl hpo hN hX hN2 hW).1
  refine ⟨finR howed, ?_⟩
  have hstream : TcpProtoSpec.streamSend a (TcpProtoSpec.proj tr) x.seg = true := by
    unfold TcpProtoSpec.streamSend TcpProtoSpec.keepAliveForm
    simp [hrst, hfin]
  have hfd : x.seg.firstDataSeq = UInt32.ofNat pl.seq.val := by
    unfold TcpProtoSpec.Segment.firstDataSeq; rw [hsyn, hseq]; rfl
  have hnew : TcpProtoSpec.newOctets a (TcpProtoSpec.proj tr) x.seg =
      pl.seq.val + pl.text.val - c.incarnation.send.max.val := by
    by_cases h0 : pl.text.val = 0
    · unfold TcpProtoSpec.newOctets
      simp only [hstream, ↓reduceIte, hlen, h0, List.range_zero, List.filter_nil, List.length_nil]
      omega
    · have hpl_end := (TcpLayerSegmentOut.PlanOk.native_bounds c pl hpo hN hX hN2 hW).2.2
      apply new_octets_from_span a (TcpProtoSpec.proj tr) x.seg pl.seq.val c.incarnation.send.max.val
        c.incarnation.send.una.val (min (c.incarnation.send.una.val + c.send_buffer.len.val)
          (c.incarnation.send.una.val + 2147483648)) pl.text.val hstream hfd hlen hsq hus
      · have fits := htext (by omega)
        omega
      · exact sentR
  rw [hnew, writtenR]
  by_cases h0 : pl.text.val = 0
  · omega
  · have := htext (by omega); omega

end plan

end TcpLayerSegmentFin

#print axioms TcpLayerSegmentFin.plan_fin_span
#print axioms TcpLayerSegmentFin.plan_fin
#print axioms TcpLayerSegmentFin.segment_fin_rfc
#print axioms TcpLayerSegmentFin.fin_after_close_rfc
