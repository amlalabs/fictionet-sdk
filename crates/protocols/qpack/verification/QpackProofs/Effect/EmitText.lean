module

public import QpackProofs.Effect.Emit
import all FictionetCodec.Groups.emit_PutBytes_new
import all FictionetCodec.Groups.parse_Seq_new
import all FictionetCodec.Groups.parse_Span_of
import all FictionetProtoQpack.Groups.qpack_huffman_bit
import all FictionetProtoQpack.Groups.qpack_put_literal
import all FictionetProtoQpack.Groups.qpack_put_text
import all FictionetProtoQpack.Groups.qpack_text_in

@[expose] public section

set_option autoImplicit false

/-! # Integers and string literals as the writers write them

`int_whole`: `PutInteger::new(p, flags, v)` with the bits `flags` above an
`N`-bit prefix writes `Qpack.intEncode N flags v` (RFC 7541 Section 5.1).
`put_text_whole`: `put_text` writes `Qpack.strEncode (N + 1) flags coded s`,
an `N + 1`-bit prefix string literal of the octets `s`, Huffman-coded when
`coded` is set (RFC 9204 Section 4.1.2). `put_literal_whole`: `put_literal`
writes a string literal of a text read from the wire; a text whose Huffman
flag is set is copied with the flag, so it is the literal of the string its
octets decode to. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_codec fictionet_proto_qpack fictionet_proto_huffman fictionet_proto_prefix_int
open Fictionet.Spec.Huffman Fictionet.Spec.Huffman.Facts

namespace QpackRefines

theorem int_whole (N : PrefixInt.PrefixSize) (p : U8) (hp : p.val = N.n) (flags : U8)
    (hf : flags.val % 2 ^ N.n = 0) (v : U64) :
    ∃ e, prefix_int.PutInteger.new p flags v = ok (.Ok e) ∧
      Whole prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit e
        (Qpack.intEncode N.n flags.val v.val) := by
  obtain ⟨e, he, hb⟩ := (PrefixIntRefines.new_spec N p hp flags v).2 hf
  refine ⟨e, he, ?_⟩
  rw [Qpack.intEncode_rfcEncode N flags.val v.val hf, ← hb]
  exact putInteger_whole e

theorem huffman_bit_eq (p : U8) (hp : p.val ≤ 7) :
    ∃ bit : U8, qpack.huffman_bit p = ok (.Ok bit) ∧ bit.val = 2 ^ p.val := by
  unfold qpack.huffman_bit
  have hn : ¬ (p > 7#u8) := by scalar_tac
  simp only [hn, ↓reduceIte]
  obtain ⟨z, hz, hzv, -⟩ := ok_of_spec (U8.ShiftLeft_spec 1#u8 p (by scalar_tac))
  simp only [hz, bind_ok]
  refine ⟨z, rfl, ?_⟩
  have h1 : (1#u8).val = 1 := rfl
  rw [hzv, Nat.shiftLeft_eq, h1, Nat.one_mul]
  have : 2 ^ p.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hp
  have hs : U8.size = 256 := by
    simp [U8.size, U8.numBits]
  rw [hs]
  exact Nat.mod_eq_of_lt (by omega)

/-- `flags` below the Huffman flag's bit: setting that bit adds it. -/
theorem or_bit (flags bit : U8) (n : Nat) (hf : flags.val % 2 ^ (n + 1) = 0)
    (hb : bit.val = 2 ^ n) : (flags ||| bit).val = flags.val + 2 ^ n := by
  rw [UScalar.val_or, hb, PrefixIntRefines.or_flags hf (by rw [Nat.pow_succ]; omega)]
  rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hf)]

theorem cast_u64_val (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  have : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ UScalarTy.U64.numBits := by
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
  omega

theorem encodeHuffman_length (s : List UInt8) :
    (encodeHuffman s).length = ((huffBits s).length + 7) / 8 := by
  have henc := encodeHuffman_encodes s
  have h := congrArg List.length henc
  rw [length_octetsBits] at h
  have ht := target_length s
  change 8 * (encodeHuffman s).length = (target s).length at h
  omega

theorem put_text_whole (N : PrefixInt.PrefixSize) (p : U8) (hp : p.val = N.n) (hN : N.n ≤ 7)
    (flags : U8) (hf : flags.val % 2 ^ (N.n + 1) = 0) (bytes : Slice U8)
    (hb : bytes.val.length ≤ Usize.max / 4) (coded : Bool) :
    ∃ t, qpack.put_text p flags bytes coded = ok (.Ok t) ∧
      Whole textEmit t (Qpack.strEncode (N.n + 1) flags.val coded
        (bytes.val.map fun b : U8 => UInt8.ofNat b.val)) := by
  obtain ⟨bit, hbit, hbv⟩ := huffman_bit_eq p (by omega)
  rw [hp] at hbv
  have hsub : N.n + 1 - 1 = N.n := by omega
  unfold qpack.put_text
  simp only [hbit, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases coded
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, CodecMeaning.putBytes_new,
      Std.uncurry_apply_pair, lift]
    have hor : (flags ||| 0#u8).val = flags.val := by
      rw [UScalar.val_or]; simp
    have hal : (flags ||| 0#u8).val % 2 ^ N.n = 0 := by
      rw [hor]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega))
        (Nat.dvd_of_mod_eq_zero hf))
    obtain ⟨e, he, hw⟩ := int_whole N p hp _ hal (UScalar.cast .U64 (Slice.len bytes))
    simp only [he, bind_ok, seq_new_eq]
    refine ⟨_, rfl, ?_⟩
    have := seq_whole hw (body_plain_whole (putBytes_whole bytes)) _ (seq_new_eq _ _)
    rw [hor, cast_u64_val] at this
    simp only [Qpack.strEncode, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hsub,
      List.length_map]
    simpa using this
  · simp only [↓reduceIte]
    obtain ⟨n, hn, hnv⟩ := HuffmanRefines.encoded_length_bounded bytes hb
    simp only [hn, bind_ok, HuffmanRefines.encode_new_spec, Std.uncurry_apply_pair, lift]
    have hor := or_bit flags bit N.n hf hbv
    have hal : (flags ||| bit).val % 2 ^ N.n = 0 := by
      rw [hor]
      have h1 : flags.val % 2 ^ N.n = 0 :=
        Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega))
          (Nat.dvd_of_mod_eq_zero hf))
      rw [Nat.add_mod, h1, Nat.mod_self]
      simp
    obtain ⟨e, he, hw⟩ := int_whole N p hp _ hal (UScalar.cast .U64 n)
    simp only [he, bind_ok, seq_new_eq]
    refine ⟨_, rfl, ?_⟩
    have := seq_whole hw (body_huffman_whole (encode_whole bytes)) _ (seq_new_eq _ _)
    rw [hor, cast_u64_val, hnv] at this
    have hl := encodeHuffman_length (bytes.val.map fun b : U8 => UInt8.ofNat b.val)
    simp only [Qpack.strEncode, ↓reduceIte, hsub]
    rw [hl]
    exact this

theorem text_in_eq (lit : fictionet_proto_hpack.hpack.Literal) (bytes : Slice U8)
    (h : lit.value.start.val ≤ lit.value.end.val ∧ lit.value.end.val ≤ bytes.val.length) :
    ∃ sl : Slice U8, qpack.text_in lit bytes = ok (.Ok sl) ∧
      sl.val = (bytes.val.drop lit.value.start.val).take (lit.value.end.val - lit.value.start.val) := by
  unfold qpack.text_in parse.Span.of
  have h1 : lit.value.start ≤ lit.value.end := by scalar_tac
  have h2 : lit.value.end ≤ bytes.length := by scalar_tac
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, h1, h2, and_self,
    ↓reduceIte, bind_ok, core.option.Option.ok_or_some]
  refine ⟨_, rfl, ?_⟩
  simp [List.slice]

/-- `put_literal` writes the string literal of a text in `bytes`: a text
with its Huffman flag set is written as it is, with the flag, so it is the
literal of the string `s` its octets decode to; any other is written by
`put_text`, Huffman-coded when `coded` is set. -/
theorem put_literal_whole (N : PrefixInt.PrefixSize) (p : U8) (hp : p.val = N.n) (hN : N.n ≤ 7)
    (flags : U8) (hf : flags.val % 2 ^ (N.n + 1) = 0) (lit : fictionet_proto_hpack.hpack.Literal)
    (bytes : Slice U8) (hb : bytes.val.length ≤ Usize.max / 4) (coded : Bool)
    (hspan : lit.value.start.val ≤ lit.value.end.val ∧ lit.value.end.val ≤ bytes.val.length) :
    ∃ t, qpack.put_literal p flags lit bytes coded = ok (.Ok t) ∧ ∀ s : List UInt8,
      (if lit.huffman then Qpack.HuffmanDecodes (((bytes.val.drop lit.value.start.val).take
          (lit.value.end.val - lit.value.start.val)).map fun b : U8 => UInt8.ofNat b.val) s
        else (((bytes.val.drop lit.value.start.val).take
          (lit.value.end.val - lit.value.start.val)).map fun b : U8 => UInt8.ofNat b.val) = s) →
      Whole textEmit t (Qpack.strEncode (N.n + 1) flags.val (lit.huffman || coded) s) := by
  obtain ⟨sl, hsl, hslv⟩ := text_in_eq lit bytes hspan
  have hslb : sl.val.length ≤ Usize.max / 4 := by
    rw [hslv, List.length_take, List.length_drop]; omega
  unfold qpack.put_literal
  simp only [hsl, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases hh : lit.huffman
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨t, ht, hw⟩ := put_text_whole N p hp hN flags hf sl hslb coded
    refine ⟨t, ht, fun s hs => ?_⟩
    rw [← hslv] at hs
    rw [Bool.false_or, ← hs]
    exact hw
  · simp only [↓reduceIte]
    obtain ⟨bit, hbit, hbv⟩ := huffman_bit_eq p (by omega)
    rw [hp] at hbv
    simp only [hbit, bind_ok, lift, CodecMeaning.putBytes_new]
    have hor := or_bit flags bit N.n hf hbv
    have hal : (flags ||| bit).val % 2 ^ N.n = 0 := by
      rw [hor]
      have h1 : flags.val % 2 ^ N.n = 0 :=
        Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega))
          (Nat.dvd_of_mod_eq_zero hf))
      rw [Nat.add_mod, h1, Nat.mod_self]
      simp
    obtain ⟨e, he, hw⟩ := int_whole N p hp _ hal (UScalar.cast .U64 (Slice.len sl))
    simp only [he, bind_ok, seq_new_eq]
    refine ⟨_, rfl, fun s hs => ?_⟩
    rw [← hslv] at hs
    have := seq_whole hw (body_plain_whole (putBytes_whole sl)) _ (seq_new_eq _ _)
    rw [hor, cast_u64_val] at this
    have henc : Qpack.huffmanEncode s = sl.val.map fun b : U8 => UInt8.ofNat b.val :=
      (huffmanDecodesTo_iff_encodeHuffman _ _).mp hs
    have hsub : N.n + 1 - 1 = N.n := by omega
    simp only [Qpack.strEncode, Bool.true_or, ↓reduceIte, hsub]
    rw [henc, List.length_map]
    simpa using this

#print axioms put_text_whole
#print axioms put_literal_whole

end QpackRefines
