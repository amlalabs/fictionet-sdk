import QuicProofs.Effect.WriteFacts
import QuicProofs.Effect.ParamFacts

/-! # Transport parameters written: effect lemmas -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts QuicFrameFacts
  QuicWriterFacts QuicWriteFacts

namespace QuicParamWriteEffect

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

/-- Output facts of `TransportParameter::write_to`. -/
structure ParamWriteOk (p : quic.TransportParameter) (bytes : Slice U8)
    (w w' : quic.wire.Writer) (d : List U8) (V : QuicSpec.Bytes) : Prop where
  wrote : Wrote w w' d
  enc : QuicSpec.TransportParameterEnc p.id.value.val V (octs d)
  meaning : QuicParamFacts.ValueMeaning bytes V p.value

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
  refine writer_put_wrote quic.PreferredHead.Insts.Fictionet_pzFromBytes
    quic.PreferredHead.Insts.Fictionet_pzIntoBytesArrayU825 25#usize (by decide)
    QuicParamFacts.preferred_head_pz_size w x (quic.PreferredHead.bytes x) (by simp) ?_
  intro s hsl
  show quic.PreferredHead.Insts.Fictionet_pzIntoBytesArrayU825.write_to_prefix x s ⦃ _ _ => _ ⦄
  apply spec_mono (quic.PreferredHead.write_to_prefix_spec x s)
  rintro ⟨r, s1⟩ hr
  have hnot : ¬ s.length < 25 := by simp only [Slice.length] at hsl ⊢; scalar_tac
  simp only [hnot, ↓reduceIte] at hr
  exact hr

theorem preferred_wrote (a : quic.PreferredAddress) (bytes : Slice U8) (w : quic.wire.Writer) :
    quic.PreferredAddress.Insts.Fictionet_proto_quicQuicWireWire.write_to a bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ c, Wrote w w' c ∧
          QuicSpec.PreferredAddressEnc (QuicParamFacts.addressOf bytes a) (octs c) ∧
          c.length = 41 + (a.connection_id.end.val - a.connection_id.start.val)
      | .Err _ => True ⦄ := by
  unfold quic.PreferredAddress.Insts.Fictionet_proto_quicQuicWireWire.write_to
  simp only [Pz.u16_new, fictionet_codec.parse.Span.len, lift, bind_ok]
  have hs := sat_sub_val a.connection_id.end a.connection_id.start
  split
  · simp
  · rename_i hle
    have h20 : a.connection_id.end.val - a.connection_id.start.val ≤ 20 := by
      simp only [max_cid_len_eq] at hle; scalar_tac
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
              refine QuicParamFacts.preferredAddressEnc_of (by simp [QuicParamFacts.addressOf])
                a.ipv4_port.hBounds (by simp [QuicParamFacts.addressOf])
                a.ipv6_port.hBounds hcl (by simp [QuicParamFacts.addressOf]) ?_
              simp only [QuicParamFacts.addressOf, quic.PreferredHead.bytes, QuicSpec.beBytes,
                u16_to_be_bytes, List.map_append, List.map_cons, List.map_nil, oct_ofNat, hcast,
                List.append_assoc, List.cons_append, List.nil_append, Array.to_slice,
                Slice.from_val, List.length_map]
            · simp [hsl]
              omega

theorem param_write_spec (p : quic.TransportParameter) (bytes : Slice U8) (w : quic.wire.Writer)
    (hw' : WOk w) :
    quic.TransportParameter.Insts.Fictionet_proto_quicQuicWireWire.write_to p bytes w ⦃ res w' _ =>
      match res with
      | .Ok _ => ∃ d V, ParamWriteOk p bytes w w' d V
      | .Err _ => True ⦄ := by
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
            have hv : (UScalar.cast .U64 (core.convert.num.FromUsizeU8.from n.width)).val =
                (octs d3).length := by
              rw [cast_u64_val, core.convert.num.FromUsizeU8.from_val_eq, List.length_map, hl3]
            have e2' : QuicSpec.VarintEnc (octs d3).length (octs d2) := by simpa [hv] using e2
            refine ⟨d1 ++ d2 ++ d3, octs d3, ParamWriteOk.mk
              (by simpa [List.append_assoc] using wrote_trans t1 (wrote_trans t2 t3))
              ⟨octs (d1 ++ d2), varints_cons e1 (varints_one e2'), by simp [List.map_append]⟩ e3⟩
      | Preferred a =>
        simp only [quic.ParameterValue.size, quic.PreferredAddress.Insts.Fictionet_proto_quicQuicWireWire.size,
          fictionet_codec.parse.Span.len, lift, bind_ok,
          QuicParamFacts.preferred_head_pz_size_val, quic.RESET_TOKEN_LEN]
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
            have hss := sat_sub_val a.connection_id.end a.connection_id.start
            have hsa := core.num.Usize.saturating_add_val_eq i
              (core.num.Usize.saturating_sub a.connection_id.end a.connection_id.start)
            have hl2 : w2.out.val.length = w.out.val.length :=
              (wrote_facts (wrote_trans t1 t2)).len_eq
            have hc : c.length ≤ w.out.val.length := by have := t3.1; omega
            have hmax : w.out.val.length ≤ Usize.max := by
              have := w.out.property; simpa [Slice.length] using this
            have hv : (UScalar.cast .U64 (core.num.Usize.saturating_add i
                (core.num.Usize.saturating_sub a.connection_id.end a.connection_id.start))).val =
                (octs c).length := by
              rw [cast_u64_val, List.length_map, hl3, hsa, UScalar.max_USize_eq, hss]
              simp at hi
              omega
            have e2' : QuicSpec.VarintEnc (octs c).length (octs d2) := by simpa [hv] using e2
            refine ⟨d1 ++ d2 ++ c, octs c, ParamWriteOk.mk
              (by simpa [List.append_assoc] using wrote_trans t1 (wrote_trans t2 t3))
              ⟨octs (d1 ++ d2), varints_cons e1 (varints_one e2'), by simp [List.map_append]⟩ e3⟩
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
            refine ⟨d1 ++ d2 ++ spanBytes bytes sp, octs (spanBytes bytes sp), ParamWriteOk.mk
              (by simpa [List.append_assoc] using wrote_trans t1 (wrote_trans t2 t3))
              ⟨octs (d1 ++ d2), varints_cons e1 (varints_one e2'), by simp [List.map_append]⟩ rfl⟩
  · simp

end QuicParamWriteEffect
