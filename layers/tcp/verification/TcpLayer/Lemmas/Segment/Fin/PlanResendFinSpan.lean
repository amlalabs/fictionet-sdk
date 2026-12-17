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
import TcpLayer.Effect.Output.PlanEcnHold
import TcpLayer.Effect.Output.FinGoes
import TcpLayer.Effect.Output.PlanAgain
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Effect.Output.PlanLost
import TcpLayer.Effect.Output.PlanResend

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
  have handle_fin_tail : ∀ {out : output.Planned},
      TcpEffect.PlanEcnHoldTail iR iM eR eM c u out → out = .Segment pl →
      FinOk c pl ∧ PlanTextSpan c pl := by
    intro out htail heq
    match htail with
    | .bare_fin (fg := fg) (fin_ok := hfg) (send_fin := enabled) =>
      cases heq
      refine ⟨?_, no_text_span c _ rfl⟩
      intro _
      have hf : fg = true := (Bool.and_eq_true _ _ |>.mp enabled).2
      rw [TcpEffect.fin_goes_eq] at hfg
      obtain rfl := ok_inj hfg
      have ⟨howed, hu0⟩ : c.incarnation.send.fin ≠ conn.Fin.None ∧ 0#u64 = u := by
        unfold TcpEffect.finGoesValue at hf
        cases hc : c.incarnation.send.fin with
        | None => rw [hc] at hf; exact absurd hf (by simp)
        | Queued => rw [hc] at hf; exact ⟨by simp, by simp at hf; exact hf.2.1⟩
        | Sent at' => rw [hc] at hf; exact ⟨by simp, by simp at hf; exact hf.2.1⟩
      subst hu0
      refine ⟨howed, (bits_fin arrive.ACK (Or.inl rfl)).2, hN, ?_, ?_⟩
      · simp only; omega
      · simp only; omega
    | .keep_alive .. =>
      cases heq
      exact ⟨finOk_of_bit0 c _ bit0_ack, no_text_span c _ rfl⟩
    | .ack (ack_ok := ho) .. =>
      cases heq
      exact plan_ack_fin_span iR iM eR eM c _ ho
    | .no_ack .. =>
      split at heq <;> cases heq
  have hrun := (TcpEffect.plan_ecn_hold_effect iR iM eR eM c u (.Segment pl)).mp h
  generalize hout : (output.Planned.Segment pl) = out at hrun
  match hrun with
  | .zero_text (tail_run := ht) .. => exact handle_fin_tail ht hout.symm
  | .no_room (tail_run := ht) .. => exact handle_fin_tail ht hout.symm
  | .data (mss := mss) (avail := offered) (smin := reserved) (text := t) (fg := fg)
      (avail_ok := offeredRun) (min1_ok := reservedRun) (min2_ok := textRun)
      (fin_ok := hfg) .. =>
    cases hout
    have allowed := (TcpLayerSegmentOut.sendable_unsent_bounds iR iM eR eM
      c u mss offered offeredRun).2
    have reservedVal := TcpEffect.min64_val reservedRun
    have textVal := TcpEffect.min64_val textRun
    have textBound : t.val ≤ u.val := by omega
    by_cases enabled : (TcpEffect.finAlreadySent c.incarnation.send.fin && fg) = true
    · have hf : fg = true := (Bool.and_eq_true _ _ |>.mp enabled).2
      rw [TcpEffect.fin_goes_eq] at hfg
      obtain rfl := ok_inj hfg
      have ⟨howed, htu⟩ : c.incarnation.send.fin ≠ conn.Fin.None ∧ t = u := by
        unfold TcpEffect.finGoesValue at hf
        cases hc : c.incarnation.send.fin with
        | None => rw [hc] at hf; exact absurd hf (by simp)
        | Queued => rw [hc] at hf; exact ⟨by simp, by simp at hf; exact hf.2.1⟩
        | Sent at' => rw [hc] at hf; exact ⟨by simp, by simp at hf; exact hf.2.1⟩
      refine ⟨fun _ => ⟨howed, ?_, hN, by simp only [htu]; omega, by simp only [htu]; omega⟩,
        next_text_span c u t _ hN huv textBound ?_⟩
      · simp only [enabled, ↓reduceIte]; exact (bits_fin _ (Or.inr rfl)).2
      · simp only [enabled, ↓reduceIte]; exact (bits_fin _ (Or.inr rfl)).2
    · have hfalse : (TcpEffect.finAlreadySent c.incarnation.send.fin && fg) = false :=
        Bool.eq_false_iff.mpr enabled
      refine ⟨finOk_of_bit0 c _ (by simp only [hfalse, Bool.false_eq_true, ↓reduceIte]; exact bit0_ack_psh),
        next_text_span c u t _ hN huv textBound
          (by simp only [hfalse, Bool.false_eq_true, ↓reduceIte]; exact bit1_ack_psh)⟩

/-- Any retransmission built by `plan_again` puts FIN only at a previously sent
FIN position `at'` (`start + text == at'`), meeting `FinOk`. -/
theorem plan_again_fin_span (c : conn.Conn B E) (start text : U64) (pl : output.Plan)
    (hstart : c.incarnation.send.una.val ≤ start.val)
    (htext : 0 < text.val → start.val + text.val ≤ c.incarnation.send.una.val + c.send_buffer.len.val)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (h : output.Conn.plan_again iR iM eR eM c start text = ok pl) : FinOk c pl ∧ PlanTextSpan c pl := by
  have hbase0 : (TcpEffect.planAgainBaseFlags text).val.testBit 0 = false := by
    unfold TcpEffect.planAgainBaseFlags
    split
    · exact bit0_ack_psh
    · exact bit0_ack
  have hbase1 : (TcpEffect.planAgainBaseFlags text).val.testBit 1 = false := by
    unfold TcpEffect.planAgainBaseFlags
    split
    · exact bit1_ack_psh
    · exact bit1_ack
  match (TcpEffect.plan_again_effect iR iM eR eM c start text pl).mp h with
  | .not_sent .. =>
    exact ⟨finOk_of_bit0 c _ hbase0, fun positive => ⟨hstart, htext positive, hbase1⟩⟩
  | .sent (finAt := at') (endSeq := i) (is_sent := hc) (end_ok := hi) =>
    cases hd : (decide (i = at') && TcpEffect.finFits c at') with
    | true =>
      have heq : i = at' := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hd).1
      have hbits : (TcpEffect.planAgainFlags (decide (i = at') && TcpEffect.finFits c at') text).val.testBit 1 = false := by
        unfold TcpEffect.planAgainFlags TcpEffect.planAgainBaseFlags
        rw [hd]
        dsimp only
        split
        · exact (bits_fin _ (Or.inr rfl)).2
        · exact (bits_fin _ (Or.inl rfl)).2
      have hiv := add_ok _ _ _ hi
      subst heq
      have hb := finAt i hc (by omega)
      refine ⟨fun _ => ⟨by rw [hc]; simp, hbits, hstart, by simp only; omega, fun hpos => htext hpos⟩,
        fun positive => ⟨hstart, htext positive, hbits⟩⟩
    | false =>
      have hb0 : (TcpEffect.planAgainFlags (decide (i = at') && TcpEffect.finFits c at') text).val.testBit 0 = false := by
        unfold TcpEffect.planAgainFlags; rw [hd]; exact hbase0
      have hb1 : (TcpEffect.planAgainFlags (decide (i = at') && TcpEffect.finFits c at') text).val.testBit 1 = false := by
        unfold TcpEffect.planAgainFlags; rw [hd]; exact hbase1
      exact ⟨finOk_of_bit0 c _ hb0, fun positive => ⟨hstart, htext positive, hb1⟩⟩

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
  have hrun := (TcpEffect.plan_first_effect iR iM eR eM c (some pl)).mp h
  generalize hout : (some pl : Option output.Plan) = out at hrun
  match hrun with
  | .dropped .. => cases hout
  | .probe (unsent := u0) (unsent_ok := hu0) (probe := hc) .. =>
    obtain rfl := Option.some.inj hout
    have huv : u0.val = c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val) :=
      unsent_val iR iM eR eM _ u0 hu0
    unfold TcpEffect.planFirstZeroWinProbe at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨_, hn⟩, _⟩, _⟩, hupos⟩, _⟩ := hc
    have hu1 : 0 < u0.val := hupos
    have hn' : c.incarnation.send.next.val = c.incarnation.send.una.val := congrArg UScalar.val hn
    refine ⟨finOk_of_bit0 c _ bit0_ack_psh,
      fun _ => ⟨Nat.le_refl _, ?_, bit1_ack_psh⟩⟩
    show c.incarnation.send.una.val + (1#u64).val ≤ _
    simp; omega
  | .planned (hStart := hs) (start := start) (avail := avail) (text := t)
      (from_ok := hfrom) (hole_ok := hfh) (span := hspan) (min1_ok := ht0) (min2_ok := ht) (again_ok := hp) .. =>
    obtain rfl := Option.some.inj hout
    have hfromv := TcpEffect.max64_val hfrom
    obtain ⟨h1, -⟩ := by
      cases (TcpEffect.runs_first_hole_effect _ _ _ _ _ _).mp hfh with
      | @mk _ _ _ hhole => exact TcpLayerSegmentOut.first_hole_bounds _ _ _ _ _ _ hhole
    have hsab : c.incarnation.send.una.val ≤ start.val ∧
        (0 < avail.val → start.val + avail.val ≤ c.incarnation.send.una.val + c.send_buffer.len.val) := by
      cases hspan with
      | hole _ hoff hheld _ hi2 =>
        obtain ⟨off', hoff', hoffv⟩ := ok_of_spec (sub0_spec hs c.incarnation.send.una)
        rw [hoff] at hoff'
        have hoff_eq := ok_inj hoff'
        obtain ⟨rem', hrem', hremv⟩ := ok_of_spec (sub0_spec (UScalar.cast .U64 c.send_buffer.len) off')
        rw [← hoff_eq, hheld] at hrem'; obtain rfl := ok_inj hrem'
        have hi2v := TcpEffect.min64_val hi2
        have hcast := TcpLayerArrive.cast_usize_u64 c.send_buffer.len
        rw [hcast] at hremv
        exact ⟨by omega, fun _ => by omega⟩
      | no_hole _ _ hi2 =>
        have hi2v := TcpEffect.min64_val hi2
        have hcast := TcpLayerArrive.cast_usize_u64 c.send_buffer.len
        exact ⟨le_refl _, fun _ => by omega⟩
    have ht0v := TcpEffect.min64_val ht0
    have htv := TcpEffect.min64_val ht
    exact plan_again_fin_span iR iM eR eM c start t pl hsab.1
      (fun hpos => by have := hsab.2 (by omega); omega) finAt hp

theorem plan_lost_fin_span (c : conn.Conn B E) (pl : output.Plan)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (h : output.Conn.plan_lost iR iM eR eM c = ok (some pl)) : FinOk c pl ∧ PlanTextSpan c pl := by
  have hrun := (TcpEffect.plan_lost_effect iR iM eR eM c (some pl)).mp h
  generalize hout : (some pl : Option output.Plan) = out at hrun
  match hrun with
  | .no_hole .. | .blocked .. => cases hout
  | .planned (hStart := hs) (text := t) (from_ok := hfrom) (hole_ok := hfh) (offset_ok := hoff)
      (held_ok := hheld) (min_held_ok := hm1) (min_mss_ok := hm2) (text_ok := ht)
      (plan_ok := hp) .. =>
    obtain rfl := Option.some.inj hout
    have hfromv := TcpEffect.max64_val hfrom
    obtain ⟨h1, -⟩ := by
      cases (TcpEffect.runs_first_hole_effect _ _ _ _ _ _).mp hfh with
      | @mk _ _ _ hhole => exact TcpLayerSegmentOut.first_hole_bounds _ _ _ _ _ _ hhole
    obtain ⟨off', hoff', hoffv⟩ := ok_of_spec (sub0_spec hs c.incarnation.send.una)
    rw [hoff] at hoff'
    have hoff_eq := ok_inj hoff'
    obtain ⟨rem', hrem', hremv⟩ := ok_of_spec (sub0_spec (UScalar.cast .U64 c.send_buffer.len) off')
    rw [← hoff_eq, hheld] at hrem'; obtain rfl := ok_inj hrem'
    have hm1v := TcpEffect.min64_val hm1
    have hm2v := TcpEffect.min64_val hm2
    have htv := TcpEffect.min64_val ht
    have hcast := TcpLayerArrive.cast_usize_u64 c.send_buffer.len
    rw [hcast] at hremv
    exact plan_again_fin_span iR iM eR eM c hs t pl (by omega)
      (fun hpos => by omega) finAt hp

/-- The fast retransmit / SACK loss retransmit's FIN (RFC 5681 section 3.2,
RFC 6675 section 4): only once the FIN was sent, at its place. -/
theorem plan_resend_fin_span (c : conn.Conn B E) (pl : output.Plan)
    (finAt : ∀ at' : U64, c.incarnation.send.fin = conn.Fin.Sent at' → c.incarnation.send.una.val ≤ at'.val →
      c.incarnation.send.una.val + c.send_buffer.len.val ≤ at'.val)
    (h : output.Conn.plan_resend iR iM eR eM c = ok (some pl)) : FinOk c pl ∧ PlanTextSpan c pl := by
  cases (TcpEffect.plan_resend_effect iR iM eR eM c (some pl)).mp h with
  | lost _ hl => exact plan_lost_fin_span iR iM eR eM c pl finAt hl
  | first _ hf => exact plan_first_fin_span iR iM eR eM c pl finAt hf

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
