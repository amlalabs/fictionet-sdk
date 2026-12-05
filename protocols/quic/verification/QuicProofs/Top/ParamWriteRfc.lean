import QuicProofs.Lemmas.WriteFacts
import QuicProofs.Top.ParamRfc

/-! # Transport parameters written against the QUIC RFC spec

`TransportParameter::write_to` (`src/quic.rs`) stated against the QUIC RFC
spec (`rfc/quic`, `QuicProtoSpec`) directly. A translated octet is the spec
octet with the same bits (`octs`); the octets of a span `sp` of the source
octets `bytes` are `span bytes sp`. Both are notations and leave no
constant behind.

* `param_write_rfc`: every transport parameter `TransportParameter::write_to`
  writes is a transport parameter on the wire (`QuicSpec.TransportParameterEnc`,
  RFC 9000 section 18: its ID, the length of its value, the value), written
  at the writer's position and nowhere else, its value as section 18.2
  says: an integer parameter one integer (`QuicSpec.IntegerValue`), the
  preferred address in its layout (`QuicSpec.PreferredAddressEnc`), any other
  the octets of its span. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts QuicFrameFacts
  QuicWriterFacts QuicWriteFacts

namespace QuicParamWriteRfc

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

set_option quotPrecheck false in
local notation:max "span " bs:max sp:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8))
  (List.take (UScalar.val (fictionet_codec.parse.Span.«end» sp) -
      UScalar.val (fictionet_codec.parse.Span.start sp))
    (List.drop (UScalar.val (fictionet_codec.parse.Span.start sp)) (Slice.val bs)))

/-- A 16-bit number's bytes are its two network-order digits. -/
theorem u16_to_be_bytes (x : U16) :
    (core.num.U16.to_be_bytes x).val = Wire.beBytes 2 x.val := by
  have number : Wire.beNat (core.num.U16.to_be_bytes x).val = x.val := by
    have digits := core.num.U16.to_be_bytes.step_spec x
    simp only [lift, WP.spec_ok] at digits
    have mapped : (x.bv.toBEBytes.map (@UScalar.mk .U8)).map U8.bv = x.bv.toBEBytes := by
      rw [List.map_map]
      exact List.map_id _
    rw [digits, ← CodecMeaning.fromBEBytes_toNat, mapped]
    rw [BitVec.fromBEBytes, BitVec.toNat_cast, BitVec.toBEBytes, List.reverse_reverse]
    rw [BitVec.fromLEBytes_toLEBytes (w := 16) (by decide)]
    rfl
  have bytes := Wire.beBytes_beNat (core.num.U16.to_be_bytes x).val
  have size : (core.num.U16.to_be_bytes x).val.length = 2 := by simp
  rw [size, number] at bytes
  exact bytes.symm

theorem head_wrote (w : quic.wire.Writer) (x : quic.PreferredHead) :
    quic.wire.Writer.put quic.PreferredHead.Insts.Fictionet_pzFromBytes
      quic.PreferredHead.Insts.Fictionet_pzIntoBytesArrayU825 w x ⦃ res w' _ =>
      match res with
      | .Ok _ => Wrote w w' (quic.PreferredHead.bytes x)
      | .Err _ => True ⦄ := by
  unfold quic.wire.Writer.put
  have hs := sat_sub_val (Slice.len w.out) w.at
  have h25 : quic.PreferredHead.Insts.Fictionet_pzFromBytes.SIZE = 25#usize := by
    simp [quic.PreferredHead.Insts.Fictionet_pzFromBytes.SIZE]
  simp only [quic.PreferredHead.Insts.Fictionet_pzFromBytes, lift, bind_ok, h25]
  split
  · simp
  · rename_i hc
    have hroom : w.at.val + 25 ≤ w.out.val.length := by
      simp only [Slice.len] at hs; scalar_tac
    step as ⟨s, back, hsv, _hsl0, hback⟩
    step with quic.PreferredHead.write_to_prefix_spec x s as ⟨r, s1, hr⟩
    have hsl : ¬ s.length < 25 := by
      simp only [Slice.length, hsv, List.length_drop]; omega
    simp only [hsl, ↓reduceIte] at hr
    obtain ⟨hr, hs1⟩ := hr
    subst hr
    step as ⟨i2, hi2⟩
    refine ⟨by simp; omega, by simp [hi2], ?_⟩
    rw [hback, hs1, hsv]
    have hd25 : (quic.PreferredHead.bytes x).length = 25 := by simp
    rw [setSlice_eq _ _ _ (by
      simp only [List.length_append, List.length_drop, hd25]; omega)]
    have hz : List.drop (w.at.val + (quic.PreferredHead.bytes x ++
        List.drop 25 (List.drop w.at.val w.out.val)).length) w.out.val = [] :=
      List.drop_eq_nil_of_le (by simp [hd25]; omega)
    simp only [put]
    rw [hz, List.drop_drop, hd25]
    simp only [List.append_nil, List.append_assoc]

/-- The spec's preferred address of a translated one, its connection ID in
`bytes`. -/
abbrev addr (bytes : Slice U8) (a : quic.PreferredAddress) : QuicSpec.PreferredAddress :=
  ⟨octs a.ipv4.val, a.ipv4_port.val, octs a.ipv6.val, a.ipv6_port.val,
    octs (spanBytes bytes a.connection_id), octs a.reset_token.val⟩

theorem preferred_wrote (a : quic.PreferredAddress) (bytes : Slice U8) (w : quic.wire.Writer)
    :
    quic.PreferredAddress.Insts.Fictionet_proto_quicQuicWireWire.write_to a bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ c, Wrote w w' c ∧ QuicSpec.PreferredAddressEnc (addr bytes a) (octs c) ∧
          c.length = 41 + (a.connection_id.end.val - a.connection_id.start.val)
      | .Err _ => True ⦄ := by
  unfold quic.PreferredAddress.Insts.Fictionet_proto_quicQuicWireWire.write_to
  simp only [Pz.u16_new, fictionet_codec.parse.Span.len, lift, bind_ok]
  have hs := sat_sub_val a.connection_id.end a.connection_id.start
  split
  · simp
  · rename_i hle
    have h20 : a.connection_id.end.val - a.connection_id.start.val ≤ 20 := by
      simp only [quic.MAX_CID_LEN] at hle; scalar_tac
    step with QuicParamFacts.validate_spec _ as ⟨res0, h0⟩
    cases res0 with
    | Err e => err_case
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with head_wrote w _ as ⟨res1, w1, b1, t1⟩
      cases res1 with
      | Err e => err_case
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step with span_wrote w1 bytes a.connection_id (wrote_ok t1) as ⟨res2, w2, b2, h2⟩
        cases res2 with
        | Err e => err_case
        | Ok u =>
          obtain ⟨t2, hse, hel⟩ := h2
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          step with bytes_wrote w2 _ (wrote_ok t2) as ⟨res3, w3, b3, t3⟩
          cases res3 with
          | Err e => trivial
          | Ok u =>
            have hsl : (spanBytes bytes a.connection_id).length =
                a.connection_id.end.val - a.connection_id.start.val := by
              simp only [spanBytes, List.length_take, List.length_drop]
              omega
            have hmin : (core.cmp.impls.OrdUsize.min
                (core.num.Usize.saturating_sub a.connection_id.end a.connection_id.start)
                (core.convert.num.FromUsizeU8.from core.num.U8.MAX)).val =
                a.connection_id.end.val - a.connection_id.start.val := by
              rw [core.cmp.impls.OrdUsize.min_val, core.convert.num.FromUsizeU8.from_val_eq, hs]
              rw [show (core.num.U8.MAX).val = 255 from rfl]
              omega
            have hcast : (UScalar.cast .U8 (core.cmp.impls.OrdUsize.min
                (core.num.Usize.saturating_sub a.connection_id.end a.connection_id.start)
                (core.convert.num.FromUsizeU8.from core.num.U8.MAX))).val =
                (spanBytes bytes a.connection_id).length := by
              rw [UScalar.cast_val_eq, hmin, hsl]
              simp only [UScalarTy.U8_numBits_eq]
              omega
            refine ⟨_, wrote_trans t1 (wrote_trans t2 t3), ?_, ?_⟩
            · have hcl : (octs (spanBytes bytes a.connection_id)).length < 2 ^ 8 := by
                rw [List.length_map, hsl]; omega
              refine ⟨by simp, a.ipv4_port.hBounds, by simp, a.ipv6_port.hBounds, hcl,
                by simp, ?_⟩
              simp only [quic.PreferredHead.bytes, QuicSpec.beBytes, u16_to_be_bytes,
                List.map_append, List.map_cons, List.map_nil, oct_ofNat, hcast, List.append_assoc,
                List.cons_append, List.nil_append, Array.to_slice, Slice.from_val, List.length_map]
            · simp [hsl]
              omega

/-- RFC 9000 section 18: `TransportParameter::write_to` writes, at the
writer's position and nowhere else, a transport parameter on the wire whose
ID is the translated parameter's and whose value is its value as section
18.2 says. -/
theorem param_write_rfc (p : quic.TransportParameter) (bytes : Slice U8) (w : quic.wire.Writer)
    (hw : w.at.val ≤ w.out.length) :
    quic.TransportParameter.Insts.Fictionet_proto_quicQuicWireWire.write_to p bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => w'.out.length = w.out.length ∧ w.at.val ≤ w'.at.val ∧
          w'.out.val.take w.at.val = w.out.val.take w.at.val ∧
          w'.out.val.drop w'.at.val = w.out.val.drop w'.at.val ∧
          ∃ V : QuicSpec.Bytes, QuicSpec.TransportParameterEnc p.id.value.val V
              (octs ((w'.out.val.drop w.at.val).take (w'.at.val - w.at.val))) ∧
            match p.value with
            | .Number n => QuicSpec.IntegerValue n.value.val V
            | .Preferred a => QuicSpec.PreferredAddressEnc
                ⟨octs a.ipv4.val, a.ipv4_port.val, octs a.ipv6.val, a.ipv6_port.val,
                  span bytes a.connection_id, octs a.reset_token.val⟩ V
            | .Bytes sp => V = span bytes sp
      | .Err _ => True ⦄ := by
  have hw' : WOk w := by simpa [WOk, Slice.length] using hw
  have fin : ∀ {w' : quic.wire.Writer} {d1 d2 d3 : List U8} {P : QuicSpec.Bytes → Prop},
      Wrote w w' (d1 ++ d2 ++ d3) → QuicSpec.VarintEnc p.id.value.val (octs d1) →
      QuicSpec.VarintEnc (octs d3).length (octs d2) → P (octs d3) →
      w'.out.length = w.out.length ∧ w.at.val ≤ w'.at.val ∧
        w'.out.val.take w.at.val = w.out.val.take w.at.val ∧
        w'.out.val.drop w'.at.val = w.out.val.drop w'.at.val ∧
        ∃ V : QuicSpec.Bytes, QuicSpec.TransportParameterEnc p.id.value.val V
            (octs ((w'.out.val.drop w.at.val).take (w'.at.val - w.at.val))) ∧ P V := by
    intro w' d1 d2 d3 P t e1 e2 hP
    obtain ⟨hl, hle, hp, hs, hd⟩ := wrote_facts t
    refine ⟨hl, hle, hp, hs, octs d3, ⟨octs (d1 ++ d2), varints_cons e1 (varints_one e2), ?_⟩, hP⟩
    rw [hd]
    simp only [List.map_append]
  obtain ⟨id, width, value⟩ := p
  unfold quic.TransportParameter.Insts.Fictionet_proto_quicQuicWireWire.write_to
  step with QuicParamFacts.pvalid_ok value id.value as ⟨b⟩
  split
  · step with varint_wrote w id hw' as ⟨res1, w1, b1, h1⟩
    cases res1 with
    | Err e => err_case
    | Ok u =>
      obtain ⟨d1, t1, e1, -⟩ := h1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      cases value with
      | Number n =>
        simp only [quic.ParameterValue.size, lift, bind_ok]
        step with varint_wrote w1 _ (wrote_ok t1) as ⟨res2, w2, b2, h2⟩
        cases res2 with
        | Err e => err_case
        | Ok u =>
          obtain ⟨d2, t2, e2, -⟩ := h2
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          step with varint_wrote w2 n (wrote_ok t2) as ⟨res3, w3, b3, h3⟩
          cases res3 with
          | Err e => trivial
          | Ok u =>
            obtain ⟨d3, t3, e3, hl3⟩ := h3
            refine fin (P := fun V => QuicSpec.IntegerValue n.value.val V)
              (by simpa [List.append_assoc] using wrote_trans t1 (wrote_trans t2 t3)) e1 ?_ e3
            have hv : (UScalar.cast .U64 (core.convert.num.FromUsizeU8.from n.width)).val =
                (octs d3).length := by
              rw [cast_u64_val, core.convert.num.FromUsizeU8.from_val_eq, List.length_map, hl3]
            simpa [hv] using e2
      | Preferred a =>
        simp only [quic.ParameterValue.size, quic.PreferredAddress.Insts.Fictionet_proto_quicQuicWireWire.size,
          fictionet_codec.parse.Span.len, lift, bind_ok]
        have h25 : quic.PreferredHead.Insts.Fictionet_pzFromBytes.SIZE = 25#usize := by
          simp [quic.PreferredHead.Insts.Fictionet_pzFromBytes.SIZE]
        simp only [h25, quic.RESET_TOKEN_LEN]
        step as ⟨i, hi⟩
        step with varint_wrote w1 _ (wrote_ok t1) as ⟨res2, w2, b2, h2⟩
        cases res2 with
        | Err e => err_case
        | Ok u =>
          obtain ⟨d2, t2, e2, -⟩ := h2
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          step with preferred_wrote a bytes w2 as ⟨res3, w3, b3, h3⟩
          cases res3 with
          | Err e => trivial
          | Ok u =>
            obtain ⟨c, t3, e3, hl3⟩ := h3
            refine fin (P := fun V => QuicSpec.PreferredAddressEnc
              ⟨octs a.ipv4.val, a.ipv4_port.val, octs a.ipv6.val, a.ipv6_port.val,
                span bytes a.connection_id, octs a.reset_token.val⟩ V)
              (by simpa [List.append_assoc] using wrote_trans t1 (wrote_trans t2 t3)) e1 ?_ e3
            have hss := sat_sub_val a.connection_id.end a.connection_id.start
            have hsa := core.num.Usize.saturating_add_val_eq i
              (core.num.Usize.saturating_sub a.connection_id.end a.connection_id.start)
            have hl2 : w2.out.val.length = w.out.val.length :=
              (wrote_facts (wrote_trans t1 t2)).1
            have hc : c.length ≤ w.out.val.length := by have := t3.1; omega
            have hmax : w.out.val.length ≤ Usize.max := by
              have := w.out.property; simpa [Slice.length] using this
            have hv : (UScalar.cast .U64 (core.num.Usize.saturating_add i
                (core.num.Usize.saturating_sub a.connection_id.end a.connection_id.start))).val =
                (octs c).length := by
              rw [cast_u64_val, List.length_map, hl3, hsa, UScalar.max_USize_eq, hss]
              simp at hi
              omega
            simpa [hv] using e2
      | Bytes sp =>
        simp only [quic.ParameterValue.size, fictionet_codec.parse.Span.len, lift, bind_ok]
        step with varint_wrote w1 _ (wrote_ok t1) as ⟨res2, w2, b2, h2⟩
        cases res2 with
        | Err e => err_case
        | Ok u =>
          obtain ⟨d2, t2, e2, -⟩ := h2
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          step with span_wrote w2 bytes sp (wrote_ok t2) as ⟨res3, w3, b3, h3⟩
          cases res3 with
          | Err e => trivial
          | Ok u =>
            obtain ⟨t3, hse, hel⟩ := h3
            have hv : (UScalar.cast .U64 (core.num.Usize.saturating_sub sp.end sp.start)).val =
                (octs (spanBytes bytes sp)).length := by
              rw [cast_u64_val, sat_sub_val, List.length_map]
              simp only [spanBytes, List.length_take, List.length_drop]
              omega
            have e2' : QuicSpec.VarintEnc (octs (spanBytes bytes sp)).length (octs d2) := by
              simpa [hv] using e2
            have h := fin (d3 := spanBytes bytes sp) (P := fun V => V = span bytes sp)
              (by simpa [List.append_assoc] using wrote_trans t1 (wrote_trans t2 t3)) e1 e2' rfl
            obtain ⟨a1, a2, a3, a4, V, hV, hVe⟩ := h
            subst hVe
            exact ⟨a1, a2, a3, a4, hV⟩
  · simp

end QuicParamWriteRfc
