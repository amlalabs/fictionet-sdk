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
variable {B : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))

/-- What a plan with the FIN bit carries (RFC 9293 section 3.10.4): the FIN
is owed, there is no SYN with it, it starts at or after SND.UNA, it ends at or
after the last queued octet, and its text ends at the last queued octet. -/
def FinOk (c : conn.Conn B) (pl : output.Plan) : Prop :=
  pl.flags.val.testBit 0 = true →
    c.send.fin ≠ conn.Fin.None ∧ pl.flags.val.testBit 1 = false ∧
    c.send.una.val ≤ pl.seq.val ∧
    c.send.una.val + c.send.buffer.len.val ≤ pl.seq.val + pl.text.val ∧
    (0 < pl.text.val → pl.seq.val + pl.text.val ≤ c.send.una.val + c.send.buffer.len.val)

theorem bit0_ack : (arrive.ACK : U8).val.testBit 0 = false := by simp [arrive.ACK]
theorem bit0_ack_psh : (arrive.ACK ||| arrive.PSH : U8).val.testBit 0 = false := by
  simp [arrive.ACK, arrive.PSH]
theorem bit0_syn_ack (f : U8) (hf : f = arrive.SYN ||| arrive.ACK) : f.val.testBit 0 = false := by
  subst hf; simp [arrive.ACK, arrive.SYN]
theorem bit0_syn : (arrive.SYN : U8).val.testBit 0 = false := by simp [arrive.SYN]
theorem bits_fin (f : U8) (hf : f = arrive.ACK ∨ f = arrive.ACK ||| arrive.PSH) :
    (f ||| arrive.FIN).val.testBit 0 = true ∧ (f ||| arrive.FIN).val.testBit 1 = false := by
  rcases hf with rfl | rfl <;> simp [arrive.ACK, arrive.PSH, arrive.FIN] <;> decide

/-- A plan without the FIN bit meets `FinOk`. -/
theorem finOk_of_bit0 (c : conn.Conn B) (pl : output.Plan) (h : pl.flags.val.testBit 0 = false) :
    FinOk c pl := fun h1 => by rw [h] at h1; exact absurd h1 (by simp)

theorem plan_ack_fin (c : conn.Conn B) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM c = ok (some pl)) : FinOk c pl := by
  unfold output.Conn.plan_ack at h
  obtain ⟨b, -, h⟩ := bind_ok_inv h
  split at h
  · obtain rfl := Option.some.inj (ok_inj h); exact finOk_of_bit0 c _ bit0_ack
  · simp at h

theorem plan_syn_fin (c : conn.Conn B) (f : U8) (pl : output.Plan) (hf : f.val.testBit 0 = false)
    (h : output.Conn.plan_syn iR iM c f = ok (some pl)) : FinOk c pl := by
  unfold output.Conn.plan_syn at h
  split at h
  · obtain rfl := Option.some.inj (ok_inj h); exact finOk_of_bit0 c _ hf
  · exact plan_ack_fin iR iM c pl h

theorem plan_ecn_hold_fin (c : conn.Conn B) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_ecn_hold iR iM c u = ok (.Segment pl)) : FinOk c pl := by
  unfold output.Conn.plan_ecn_hold at h
  obtain ⟨b, -, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨f, -, h⟩ := bind_ok_inv h
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    have hiv : i = arrive.ACK ||| arrive.PSH := by simp only [lift] at hi; exact (ok_inj hi).symm
    split at h <;>
    · have e := ok_inj h; simp only [output.Planned.Segment.injEq] at e; subst e
      exact finOk_of_bit0 c _ (by simp only; rw [hiv]; exact bit0_ack_psh)
  · obtain ⟨b2, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨i, -, h⟩ := bind_ok_inv h
      have e := ok_inj h; simp only [output.Planned.Segment.injEq] at e; subst e
      exact finOk_of_bit0 c _ bit0_ack
    · obtain ⟨o, ho, h⟩ := bind_ok_inv h
      split at h
      · split at h <;> simp at h
      · rename_i p
        have e := ok_inj h; simp only [output.Planned.Segment.injEq] at e; subst e
        exact plan_ack_fin iR iM c p ho

/-- The fast retransmit's FIN (RFC 5681 section 3.2, the FIN with the last
outstanding octet): only once the FIN was sent, at its place; given that the
place of a sent FIN not yet acknowledged follows every queued octet. -/
theorem plan_resend_fin (c : conn.Conn B) (pl : output.Plan)
    (finAt : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → c.send.una.val ≤ at'.val →
      c.send.una.val + c.send.buffer.len.val ≤ at'.val)
    (h : output.Conn.plan_resend iR iM c = ok pl) : FinOk c pl := by
  unfold output.Conn.plan_resend at h
  obtain ⟨sack_on, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨start, avail⟩, hsa, h⟩ := bind_ok_inv h
  have hsab : c.send.una.val ≤ start.val ∧
      (0 < avail.val → start.val + avail.val ≤ c.send.una.val + c.send.buffer.len.val) := by
    split at hsa
    · obtain ⟨⟨hs, he⟩, hfh, hsa⟩ := bind_ok_inv hsa
      obtain ⟨h1, -⟩ := TcpLayerSegmentOut.first_hole_bounds _ _ _ _ _ hfh
      simp only [uncurry_apply_pair] at hsa
      split at hsa
      · obtain ⟨off, hoff, hsa⟩ := bind_ok_inv hsa
        obtain ⟨off', hoff', hoffv⟩ := ok_of_spec (sub0_spec hs c.send.una)
        rw [hoff] at hoff'; obtain rfl := ok_inj hoff'
        simp only [lift, bind_ok] at hsa
        obtain ⟨rem, hrem, hsa⟩ := bind_ok_inv hsa
        obtain ⟨rem', hrem', hremv⟩ := ok_of_spec (sub0_spec (UScalar.cast .U64 c.send.buffer.len) off)
        rw [hrem] at hrem'; obtain rfl := ok_inj hrem'
        obtain ⟨i1, hi1, hsa⟩ := bind_ok_inv hsa
        obtain ⟨i2, hi2, hsa⟩ := bind_ok_inv hsa
        have hi2v := min64_val _ _ _ hi2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsa)
        have hcast := TcpLayerArrive.cast_usize_u64 c.send.buffer.len
        refine ⟨h1, fun hpos => ?_⟩
        rw [hcast] at hremv
        omega
      · obtain ⟨i, -, hsa⟩ := bind_ok_inv hsa
        simp only [lift, bind_ok] at hsa
        obtain ⟨i2, hi2, hsa⟩ := bind_ok_inv hsa
        have hi2v := min64_val _ _ _ hi2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsa)
        have hcast := TcpLayerArrive.cast_usize_u64 c.send.buffer.len
        exact ⟨le_refl _, fun _ => by omega⟩
    · obtain ⟨i, -, hsa⟩ := bind_ok_inv hsa
      simp only [lift, bind_ok] at hsa
      obtain ⟨i2, hi2, hsa⟩ := bind_ok_inv hsa
      have hi2v := min64_val _ _ _ hi2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsa)
      have hcast := TcpLayerArrive.cast_usize_u64 c.send.buffer.len
      exact ⟨le_refl _, fun _ => by omega⟩
  simp only [uncurry_apply_pair] at h
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  have htv := min64_val _ _ _ ht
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
    intro _
    -- The FIN goes only as the FIN already sent, at its place.
    cases hc : c.send.fin with
    | None => rw [hc] at hfin; rw [← ok_inj hfin] at hf; exact absurd hf (by simp)
    | Queued => rw [hc] at hfin; rw [← ok_inj hfin] at hf; exact absurd hf (by simp)
    | Sent at' =>
      rw [hc] at hfin
      obtain ⟨i, hi, hfin⟩ := bind_ok_inv hfin
      have hiv := add_ok _ _ _ hi
      have hat : i = at' := by rw [← ok_inj hfin] at hf; simpa using hf
      subst hat
      have hb := finAt i hc (by omega)
      refine ⟨by simp, ?_, hsab.1, by simp only; omega, fun hpos => ?_⟩
      · simp only; rw [hfl1v]; exact (bits_fin fl hflv).2
      · simp only at hpos ⊢; exact hsab.2 (by omega) |>.trans' (by omega)
  · rw [← ok_inj h]
    exact finOk_of_bit0 c _ (by
      simp only; rcases hflv with rfl | rfl
      · exact bit0_ack
      · exact bit0_ack_psh)

theorem unsent_val (c : conn.Conn B) (u : U64) (h : conn.Conn.unsent iR iM c = ok u) :
    u.val = c.send.buffer.len.val - (c.send.next.val - c.send.una.val) := by
  unfold conn.Conn.unsent at h
  obtain ⟨sent, hs, h⟩ := bind_ok_inv h
  obtain ⟨s', hs', hsv⟩ := ok_of_spec (sub0_spec c.send.next c.send.una)
  rw [hs] at hs'; obtain rfl := ok_inj hs'
  simp only [lift, bind_ok] at h
  obtain ⟨u', hu', huv⟩ := ok_of_spec (sub0_spec (UScalar.cast .U64 c.send.buffer.len) sent)
  rw [h] at hu'; obtain rfl := ok_inj hu'
  rw [huv, TcpLayerArrive.cast_usize_u64, hsv]

/-- RFC 9293 section 3.10.4: a plan with the FIN bit is owed one and follows
every queued octet (`FinOk`). Hypotheses, each a layer invariant of every
reachable row: SND.UNA ≤ `send.next`, and the place of a sent FIN not yet
acknowledged follows every queued octet (the place it was first sent at,
by this theorem, and no SEND is taken after CLOSE). -/
theorem plan_fin (c : conn.Conn B) (pl : output.Plan)
    (hN : c.send.una.val ≤ c.send.next.val)
    (finAt : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → c.send.una.val ≤ at'.val →
      c.send.una.val + c.send.buffer.len.val ≤ at'.val)
    (h : output.Conn.plan iR iM c = ok (.Segment pl)) : FinOk c pl := by
  have son : ∀ o, output.segment_or_nothing o = ok (.Segment pl) → o = some pl := by
    intro o ho
    unfold output.segment_or_nothing at ho
    split at ho
    · simp at ho
    · have := ok_inj ho; simp only [output.Planned.Segment.injEq] at this; rw [this]
  have handle_main : ∀ (c' : conn.Conn B) (u : U64),
      c'.send.fin = c.send.fin → c'.send.next = c.send.next →
      u.val = c.send.buffer.len.val - (c.send.next.val - c.send.una.val) →
      (do
        let text ← if u > 0#u64 then output.Conn.sendable_unsent iR iM c' u else ok 0#u64
        let fin ← output.Conn.fin_goes iR iM c' text u
        if (text > 0#u64) || fin then
          let flags ← if text > 0#u64 then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK
          if fin then
            let flags1 ← lift (flags ||| arrive.FIN)
            ok (output.Planned.Segment { seq := c.send.next, text, flags := flags1 })
          else
            ok (output.Planned.Segment { seq := c.send.next, text, flags })
        else
          let b3 ← seq.reached c.timers.persist c.now
          if b3 && (u > 0#u64) then
            let fits ← output.Conn.fits iR iM c' u
            let i1 ← lift (arrive.ACK ||| arrive.PSH)
            if fits > 0#u64 then
              ok (output.Planned.Segment { seq := c.send.next, text := fits, flags := i1 })
            else
              ok (output.Planned.Segment { seq := c.send.next, text := 1#u64, flags := i1 })
          else
            let b4 ← match c'.keep_alive_owed with
              | conn.KeepAlive.No => ok false
              | conn.KeepAlive.Owed => ok true
            if b4 && (c.send.max = c.send.una) then
              let i1 ← c.send.next - 1#u64
              ok (output.Planned.Segment { seq := i1, text := 0#u64, flags := arrive.ACK })
            else
              let o ← output.Conn.plan_ack iR iM c'
              match o with
              | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
              | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) → FinOk c pl := by
    intro c' u hfin hnx huv hs
    obtain ⟨t, -, hs⟩ := bind_ok_inv hs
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
        intro _
        unfold output.Conn.fin_goes at hfg
        have ⟨howed, htu⟩ : c.send.fin ≠ conn.Fin.None ∧ t = u := by
          rw [hfin] at hfg
          cases hc : c.send.fin with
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
      · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
        exact finOk_of_bit0 c _ (by
          simp only; rcases hflv with rfl | rfl
          · exact bit0_ack
          · exact bit0_ack_psh)
    · obtain ⟨b, hb, hs⟩ := bind_ok_inv hs
      split at hs
      · obtain ⟨f, hf, hs⟩ := bind_ok_inv hs
        obtain ⟨i1, hi1, hs⟩ := bind_ok_inv hs
        have hi1v : i1 = arrive.ACK ||| arrive.PSH := by simp only [lift] at hi1; exact (ok_inj hi1).symm
        split at hs <;>
        · have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
          exact finOk_of_bit0 c _ (by simp only; rw [hi1v]; exact bit0_ack_psh)
      · obtain ⟨b2, -, hs⟩ := bind_ok_inv hs
        split at hs
        · obtain ⟨i, -, hs⟩ := bind_ok_inv hs
          have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
          exact finOk_of_bit0 c _ bit0_ack
        · obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
          split at hs
          · split at hs <;> simp at hs
          · rename_i p
            have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
            have hp := plan_ack_fin iR iM c' p ho
            intro hb0
            exact absurd hb0 (by
              unfold output.Conn.plan_ack at ho
              obtain ⟨_, -, ho⟩ := bind_ok_inv ho
              split at ho
              · obtain rfl := Option.some.inj (ok_inj ho); rw [bit0_ack]; simp
              · simp at ho)
  have ite_ok : ∀ {α : Type} {P : Prop} {p : Prop} [Decidable p] {a b : Result α} {r : α},
      (if p then a else b) = ok r → (a = ok r → P) → (b = ok r → P) → P := by
    intro α P p _ a b r h ha hb
    split at h
    · exact ha h
    · exact hb h
  have opn : output.Conn.plan_open iR iM c = ok (.Segment pl) → FinOk c pl := by
    intro hs
    unfold output.Conn.plan_open at hs
    apply ite_ok hs
    · intro hs
      obtain ⟨i, hi, hs⟩ := bind_ok_inv hs
      obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
      have := son o hs; subst this
      exact plan_syn_fin iR iM c i pl (bit0_syn_ack i (by simp only [lift] at hi; exact (ok_inj hi).symm)) ho
    · intro hs
      obtain ⟨⟨r, b⟩, hrb, hs⟩ := bind_ok_inv hs
      have hr : r = c.resend := by
        cases hc : c.resend <;> rw [hc] at hrb <;> exact (Prod.mk.inj (ok_inj hrb)).1.symm
      subst hr
      simp only [uncurry_apply_pair] at hs
      apply ite_ok hs
      · intro hs
        obtain ⟨p, hp, hs⟩ := bind_ok_inv hs
        have e := ok_inj hs; simp only [output.Planned.Segment.injEq] at e; subst e
        have hf := plan_resend_fin iR iM _ _ (by simpa using finAt) hp
        simpa using hf
      · intro hs
        obtain ⟨u, hu, hs⟩ := bind_ok_inv hs
        have huv : u.val = c.send.buffer.len.val - (c.send.next.val - c.send.una.val) := by
          have := unsent_val iR iM _ u hu; simpa using this
        apply ite_ok hs
        · intro hs
          obtain ⟨⟨f, b1⟩, hfb, hs⟩ := bind_ok_inv hs
          have hf : f = c.send.fin := by
            cases hc : c.send.fin <;> rw [hc] at hfb <;> exact (Prod.mk.inj (ok_inj hfb)).1.symm
          subst hf
          simp only [uncurry_apply_pair] at hs
          obtain ⟨⟨owed, b2⟩, hob, hs⟩ := bind_ok_inv hs
          have ho : owed = c.keep_alive_owed := by
            cases hc : c.keep_alive_owed <;> rw [hc] at hob <;> exact (Prod.mk.inj (ok_inj hob)).1.symm
          subst ho
          simp only [uncurry_apply_pair] at hs
          apply ite_ok hs
          · intro hs
            obtain ⟨o, ho, hs⟩ := bind_ok_inv hs
            have := son o hs; subst this
            have hf := plan_ack_fin iR iM _ _ ho
            simpa using hf
          · intro hs
            obtain ⟨_, -, hs⟩ := bind_ok_inv hs
            apply ite_ok hs
            · intro hs
              apply ite_ok hs
              · intro hs; have hf := plan_ecn_hold_fin iR iM _ _ _ hs; simpa using hf
              · intro hs; exact handle_main _ u rfl rfl huv hs
            · intro hs; exact handle_main _ u rfl rfl huv hs
        · intro hs
          obtain ⟨_, -, hs⟩ := bind_ok_inv hs
          apply ite_ok hs
          · intro hs
            apply ite_ok hs
            · intro hs; have hf := plan_ecn_hold_fin iR iM _ _ _ hs; simpa using hf
            · intro hs; exact handle_main _ u rfl rfl huv hs
          · intro hs; exact handle_main _ u rfl rfl huv hs
  unfold output.Conn.plan at h
  split at h
  all_goals first
    | exact opn h
    | (obtain ⟨o, ho, h⟩ := bind_ok_inv h
       have := son o h; subst this
       first
         | exact plan_ack_fin iR iM c pl ho
         | exact plan_syn_fin iR iM c _ pl bit0_syn ho)
    | (obtain ⟨i, hi, h⟩ := bind_ok_inv h
       obtain ⟨o, ho, h⟩ := bind_ok_inv h
       have := son o h; subst this
       exact plan_syn_fin iR iM c i pl
         (bit0_syn_ack i (by simp only [lift] at hi; exact (ok_inj hi).symm)) ho)

/-! ## The FIN and SYN bits on the wire -/

theorem or_preserves_bit (f m : U8) (k : Nat) (hm : m.val.testBit k = false) :
    (f ||| m).val.testBit k = f.val.testBit k := by
  rw [UScalar.val_or, Nat.testBit_or, hm, Bool.or_false]

/-- The SYN and FIN bits of the header `outgoing` fills are the plan's: the
ECN bits (ECE, CWR) and URG it may add are other bits. -/
theorem outgoing_bit (c : conn.Conn B) (pl : output.Plan) (win : U16)
    (o : fictionet_proto_tcp.segment.Outgoing) (k : Nat) (hk : k = 0 ∨ k = 1)
    (h : output.Conn.outgoing iR iM c pl win = ok o) :
    o.flags.val.testBit k = pl.flags.val.testBit k := by
  have hece : arrive.ECE.val.testBit k = false := by
    rcases hk with rfl | rfl <;> simp only [arrive.ECE] <;> decide
  have hcwr : arrive.CWR.val.testBit k = false := by
    rcases hk with rfl | rfl <;> simp only [arrive.CWR] <;> decide
  have hurg : arrive.URG.val.testBit k = false := by
    rcases hk with rfl | rfl <;> simp only [arrive.URG] <;> decide
  unfold output.Conn.outgoing at h
  obtain ⟨i, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨c1, ack⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair, lift, bind_ok] at h
  obtain ⟨⟨e, ecn_on⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨e1, ecn_en⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨s0, fl0⟩, hfl0, h⟩ := bind_ok_inv h
  have hfl0_b : fl0.val.testBit k = pl.flags.val.testBit k := by
    have hececwr : (arrive.ECE ||| arrive.CWR).val.testBit k = false := by
      rw [UScalar.val_or, Nat.testBit_or, hece, hcwr]; rfl
    split at hfl0
    · obtain ⟨i3, hi3, hfl0⟩ := bind_ok_inv hfl0
      obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hfl0)
      split at hi3
      · rw [← ok_inj hi3]; exact or_preserves_bit _ _ k hececwr
      · split at hi3
        · rw [← ok_inj hi3]; exact or_preserves_bit _ _ k hece
        · rw [← ok_inj hi3]
    · split at hfl0
      · obtain ⟨fl1, hfl1, hfl0⟩ := bind_ok_inv hfl0
        have hfl1_b : fl1.val.testBit k = pl.flags.val.testBit k := by
          split at hfl1
          · rw [← ok_inj hfl1]; exact or_preserves_bit _ _ k hece
          · rw [← ok_inj hfl1]
        obtain ⟨i3, hi3, hfl0⟩ := bind_ok_inv hfl0
        obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hfl0)
        split at hi3
        · rw [← ok_inj hi3, or_preserves_bit _ _ k hcwr, hfl1_b]
        · rw [← ok_inj hi3, hfl1_b]
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hfl0); rfl
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨fl1, urg⟩, hfl1, h⟩ := bind_ok_inv h
  have hfl1_b : fl1.val.testBit k = pl.flags.val.testBit k := by
    split at hfl1
    · obtain ⟨_, _, hfl1⟩ := bind_ok_inv hfl1
      obtain ⟨_, _, hfl1⟩ := bind_ok_inv hfl1
      obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hfl1)
      rw [or_preserves_bit _ _ k hurg, hfl0_b]
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hfl1); exact hfl0_b
  obtain ⟨sq, -, h⟩ := bind_ok_inv h
  obtain ⟨op, -, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  exact hfl1_b

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as the spec's. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

/-- The FIN and SYN bits of the segment `write` writes are the plan's. -/
theorem write_flags (c : conn.Conn B) (b : output.Built) (out out' : Slice U8)
    (hsz : b.plan.text.val % 2 ^ System.Platform.numBits + 8 ≤ Usize.max)
    (hsum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const c.ends.network = ok pc ∧
      c.tx_base_sum.val = pc.val + c.ends.local_port.val + c.ends.remote_port.val)
    (hml : fictionet_proto_tcp.segment.max_segment_len c.ends.network = ok c.tx_max_len)
    (hbuf : ∃ st, iR.as_ref c.send.buffer.storage = ok st)
    (h : output.Conn.write iR iM c b out = ok (true, out')) :
    ∃ s : TcpProtoSpec.Segment,
      TcpProtoSpec.Encodes net⟦c.ends.network⟧ (TcpProtoSpec.WireRoundTrip.sent net⟦c.ends.network⟧ s)
        ⟪out'.val⟫ ∧
      s.header.flags.fin = b.plan.flags.val.testBit 0 ∧
      s.header.flags.syn = b.plan.flags.val.testBit 1 := by
  unfold output.Conn.write at h
  simp only [lift, bind_ok] at h
  have htv : (UScalar.cast UScalarTy.Usize b.plan.text).val =
      b.plan.text.val % 2 ^ System.Platform.numBits := by
    rw [UScalar.cast_val_eq]; rfl
  generalize ht : UScalar.cast UScalarTy.Usize b.plan.text = text at h htv
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hi1v := add_ok _ _ _ hi1
  split at h
  · simp at h
  rename_i hne
  have hol : out.length = b.header.val + text.val := by
    have : (↑out : List U8).length = i1.val := by simpa using hne
    show out.val.length = _
    rw [this, hi1v]
  obtain ⟨nf, -, h⟩ := bind_ok_inv h
  split at h
  · -- Full-header path via `begin_syn` → `segment.begin`.
    obtain ⟨⟨s1, back⟩, hs1, h⟩ := bind_ok_inv h
    obtain ⟨⟨s1', back'⟩, hs1', hs1v, hs1l, hback⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
        (by show b.header.val ≤ out.length; omega))
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1)
    subst e1 e2
    obtain ⟨⟨osum, s2⟩, hbeg, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · simp at h
    rename_i sum
    unfold output.Conn.begin_syn at hbeg
    obtain ⟨o, ho, hbeg⟩ := bind_ok_inv hbeg
    simp only [lift, bind_ok] at hbeg
    have hb0 := outgoing_bit iR iM c b.plan b.window o 0 (Or.inl rfl) ho
    have hb1 := outgoing_bit iR iM c b.plan b.window o 1 (Or.inr rfl) ho
    have hemp : ((Std.Array.empty U8).to_slice).val = [] := by simp [Std.Array.empty]
    obtain ⟨r0, hr0, hp0⟩ := ok_of_spec (TcpSegmentRfc.begin_spec c.ends.network o
      (Std.Array.empty U8).to_slice s1' text)
    rw [hbeg] at hr0
    obtain rfl := ok_inj hr0
    simp only [hemp] at hp0
    obtain ⟨hhl, hs2v, hhs⟩ := hp0
    obtain ⟨st, s, hst, henc, hencs, hs_seq, hs_ack, hs_fl, hs_len, hs_data⟩ :=
      TcpLayerSegmentOut.finish_write_ok iR iM c b o out out' s1' s2 back' text sum hol htv hsz hs1l
        hback hhl hs2v hhs hbuf h
    refine ⟨s, hencs, ?_, ?_⟩
    · rw [hs_fl, ← hb0]; rfl
    · rw [hs_fl, ← hb1]; rfl
  · -- Established (non-full-header) fast path via `begin_established`.
    obtain ⟨⟨c1, ack⟩, hack, h⟩ := bind_ok_inv h
    have hc1 : c1 = c := by
      split at hack
      · obtain ⟨_, _, hack⟩ := bind_ok_inv hack
        exact (Prod.mk.inj (ok_inj hack)).1.symm
      · exact (Prod.mk.inj (ok_inj hack)).1.symm
    subst c1
    obtain ⟨⟨st0, b0⟩, hstb, h⟩ := bind_ok_inv h
    have hst0 : st0 = c.agreed.stamps := by
      cases hc : c.agreed.stamps <;> rw [hc] at hstb <;> exact (Prod.mk.inj (ok_inj hstb)).1.symm
    subst hst0
    simp only [uncurry_apply_pair] at h
    obtain ⟨timestamps, -, h⟩ := bind_ok_inv h
    obtain ⟨sq, hsq, h⟩ := bind_ok_inv h
    obtain ⟨⟨s1, back⟩, hs1, h⟩ := bind_ok_inv h
    obtain ⟨⟨s1', back'⟩, hs1', hs1v, hs1l, hback⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
        (by show b.header.val ≤ out.length; omega))
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1)
    subst e1 e2
    obtain ⟨⟨osum, s2⟩, hbeg, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · simp at h
    rename_i sum
    obtain ⟨pc, hpc, hbs⟩ := hsum
    obtain ⟨hhl, hs2v, hhs⟩ := TcpLayerSegmentOut.begin_established_spec c.ends.network c.tx_base_sum
      pc c.tx_max_len c.ends.local_port c.ends.remote_port sq ack b.plan.flags b.window timestamps
      s1' text sum s2 hpc hbs hml hbeg
    obtain ⟨st, s, hst, henc, hencs, hs_seq, hs_ack, hs_fl, hs_len, hs_data⟩ :=
      TcpLayerSegmentOut.finish_write_ok iR iM c b _ out out' s1' s2 back' text sum hol htv hsz hs1l
        hback hhl hs2v hhs hbuf h
    refine ⟨s, hencs, ?_, ?_⟩
    · rw [hs_fl]; rfl
    · rw [hs_fl]; rfl

/-! ## The top theorem -/

theorem ofNat32_add (a b : Nat) : UInt32.ofNat a + UInt32.ofNat b = UInt32.ofNat (a + b) := by
  apply UInt32.toNat_inj.mp
  simp [UInt32.toNat_add, UInt32.toNat_ofNat, Nat.add_mod]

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
theorem segment_fin_rfc (c : conn.Conn B) (pl : output.Plan)
    (b : output.Built) (out out' : Slice U8)
    (hN : c.send.una.val ≤ c.send.next.val) (hX : c.send.next.val ≤ c.send.max.val)
    (hN2 : c.send.max.val - c.send.una.val ≤ 1073741826)
    (hW : c.send.window.val ≤ 1073741824)
    (hsum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const c.ends.network = ok pc ∧
      c.tx_base_sum.val = pc.val + c.ends.local_port.val + c.ends.remote_port.val)
    (hml : fictionet_proto_tcp.segment.max_segment_len c.ends.network = ok c.tx_max_len)
    (hbuf : ∃ st, iR.as_ref c.send.buffer.storage = ok st)
    (finAt : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → c.send.una.val ≤ at'.val →
      c.send.una.val + c.send.buffer.len.val ≤ at'.val)
    (hplan : output.Conn.plan iR iM c = ok (.Segment pl))
    (hbuild : output.Conn.build iR iM c pl = ok (some b))
    (hw : output.Conn.write iR iM c b out = ok (true, out')) :
    ∀ s : TcpProtoSpec.Segment, TcpProtoSpec.decode net⟦c.ends.network⟧ ⟪out'.val⟫ = .ok s →
      s.header.flags.fin = pl.flags.val.testBit 0 ∧
      (s.header.flags.fin = true →
        c.send.fin ≠ conn.Fin.None ∧ s.header.flags.syn = false ∧
        c.send.una.val ≤ pl.seq.val ∧
        c.send.una.val + c.send.buffer.len.val ≤ pl.seq.val + pl.text.val ∧
        (0 < pl.text.val → pl.seq.val + pl.text.val ≤ c.send.una.val + c.send.buffer.len.val) ∧
        s.header.seq = UInt32.ofNat pl.seq.val ∧ s.data.length = pl.text.val ∧
        TcpProtoSpec.finSeqOf s = UInt32.ofNat (pl.seq.val + pl.text.val)) := by
  intro s hs
  obtain ⟨s1, hs1, hseq, -, -, hlen, -⟩ :=
    TcpLayerSegmentOut.segment_out_rfc iR iM c pl b out out' hN hX hN2 hW hsum hml hbuf hplan hbuild hw
  have e1 : s = s1 := by
    have h' := hs.symm.trans hs1
    injection h'
  subst e1
  have hpo := TcpLayerSegmentOut.plan_ok iR iM c pl hplan
  have hbp := TcpLayerSegmentOut.build_facts iR iM c pl b hbuild
  have hpow : 4294967296 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have htlt : pl.text.val ≤ 1073741826 := by
    rcases hpo with ⟨-, h0 | ⟨h1', -⟩ | ⟨h1', -⟩⟩ | ⟨-, h0⟩ | ⟨h0', h1', -, -⟩ | ⟨-, h0, -⟩ <;> omega
  have hmax : 4294967295 ≤ Usize.max := by
    rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
  obtain ⟨s2, hencs, hfin, hsyn⟩ := write_flags iR iM c b out out'
    (by rw [hbp, Nat.mod_eq_of_lt (by omega)]; omega) hsum hml hbuf hw
  have e2 : TcpProtoSpec.WireRoundTrip.sent net⟦c.ends.network⟧ s2 = s := by
    have h' := hencs.1.symm.trans hs
    injection h'
  have hfl : s.header.flags = s2.header.flags := by
    rw [← e2]; simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]
  rw [hbp] at hfin hsyn
  have hfin' : s.header.flags.fin = pl.flags.val.testBit 0 := by rw [hfl, hfin]
  refine ⟨hfin', fun hf => ?_⟩
  rw [hfin'] at hf
  obtain ⟨h1, h2, h3, h4, h5⟩ := plan_fin iR iM c pl hN finAt hplan hf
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
theorem fin_after_close_rfc {M : Type} (c : conn.Conn B) (pl : output.Plan)
    (b : output.Built) (out out' : Slice U8)
    (hN : c.send.una.val ≤ c.send.next.val) (hX : c.send.next.val ≤ c.send.max.val)
    (hN2 : c.send.max.val - c.send.una.val ≤ 1073741826)
    (hW : c.send.window.val ≤ 1073741824)
    (hsum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const c.ends.network = ok pc ∧
      c.tx_base_sum.val = pc.val + c.ends.local_port.val + c.ends.remote_port.val)
    (hml : fictionet_proto_tcp.segment.max_segment_len c.ends.network = ok c.tx_max_len)
    (hbuf : ∃ st, iR.as_ref c.send.buffer.storage = ok st)
    (finAt : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → c.send.una.val ≤ at'.val →
      c.send.una.val + c.send.buffer.len.val ≤ at'.val)
    (hplan : output.Conn.plan iR iM c = ok (.Segment pl))
    (hbuild : output.Conn.build iR iM c pl = ok (some b))
    (hw : output.Conn.write iR iM c b out = ok (true, out'))
    (a : TcpProtoSpec.Agreed) (tr : List (TcpProtoSpec.Entry M))
    (x : TcpProtoSpec.Tx) (m : TcpProtoSpec.SendMore)
    (hx : TcpProtoSpec.decode net⟦c.ends.network⟧ ⟪out'.val⟫ = .ok x.seg)
    (prior : TcpProtoSpec.FinAfterCloseOk a tr)
    (finR : c.send.fin ≠ conn.Fin.None → List.any tr TcpProtoSpec.Entry.closeCall = true)
    (sentR : ∀ y : Nat, c.send.una.val ≤ y → y < c.send.una.val + c.send.buffer.len.val →
      TcpProtoSpec.sentBefore a (TcpProtoSpec.proj tr) (UInt32.ofNat y) = decide (y < c.send.max.val))
    (writtenR : TcpProtoSpec.written tr =
      TcpProtoSpec.sentNew a tr + (c.send.una.val + c.send.buffer.len.val - c.send.max.val)) :
    TcpProtoSpec.FinAfterCloseOk a (tr ++ [TcpProtoSpec.Entry.sent x m]) := by
  unfold TcpProtoSpec.FinAfterCloseOk
  rw [TcpLayerUser.forall_snoc]
  refine ⟨prior, ?_⟩
  simp only
  intro hfin hrst
  obtain ⟨-, hrow⟩ := segment_fin_rfc iR iM c pl b out out' hN hX hN2 hW hsum hml hbuf finAt
    hplan hbuild hw x.seg hx
  obtain ⟨howed, hsyn, hus, hend, htext, hseq, hlen, -⟩ := hrow hfin
  have hpo := TcpLayerSegmentOut.plan_ok iR iM c pl hplan
  have hsq : pl.seq.val ≤ c.send.max.val := by
    rcases hpo with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, -, e | e⟩ | ⟨e, -, -⟩
    · rw [e]; exact hX
    · rw [e]
    · rw [e]; omega
    · omega
    · omega
  refine ⟨finR howed, ?_⟩
  have hstream : TcpProtoSpec.streamSend a (TcpProtoSpec.proj tr) x.seg = true := by
    unfold TcpProtoSpec.streamSend TcpProtoSpec.keepAliveForm
    simp [hrst, hfin]
  have hfd : x.seg.firstDataSeq = UInt32.ofNat pl.seq.val := by
    unfold TcpProtoSpec.Segment.firstDataSeq; rw [hsyn, hseq]; rfl
  have hnew : TcpProtoSpec.newOctets a (TcpProtoSpec.proj tr) x.seg =
      pl.seq.val + pl.text.val - c.send.max.val := by
    unfold TcpProtoSpec.newOctets
    simp only [hstream, ↓reduceIte]
    rw [hlen, hfd]
    by_cases h0 : pl.text.val = 0
    · rw [h0]; simp; omega
    · have hfilter : (List.range pl.text.val).filter
            (fun i => !TcpProtoSpec.sentBefore a (TcpProtoSpec.proj tr)
              (UInt32.ofNat pl.seq.val + UInt32.ofNat i)) =
          (List.range pl.text.val).filter (fun i => !decide (pl.seq.val + i < c.send.max.val)) := by
        apply List.filter_congr
        intro i hi
        rw [List.mem_range] at hi
        rw [ofNat32_add, sentR _ (by omega) (by have := htext (by omega); omega)]
      rw [hfilter, count_past _ _ _ hsq]
  rw [hnew, writtenR]
  by_cases h0 : pl.text.val = 0
  · omega
  · have := htext (by omega); omega

end plan

end TcpLayerSegmentFin

#print axioms TcpLayerSegmentFin.plan_fin
#print axioms TcpLayerSegmentFin.segment_fin_rfc
#print axioms TcpLayerSegmentFin.fin_after_close_rfc
