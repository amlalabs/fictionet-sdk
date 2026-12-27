import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Handshake.DiscardedHelpers.PredictedOptionsSpec
import TcpLayer.Effect.Arrive.SegOf
import TcpSegmentRfc.Constants

/-! # The header words `Tcp::take` reads are the decoder's segment (`TcpLayerTopDataTakePredictedDecode`)

`Tcp::take`'s header-predicted branch (crates/layers/tcp/src/lib.rs) reads the fixed
header as five big-endian words and, for a 32-octet header, the option area
as three more; `take_general` decodes the same octets with
`segment::decode_received` and builds the `Seg` with `seg_of`. On octets
`decode_received` accepts:

* `decode_received_ok_parts`: the decoder's fields are `segment::fields` of
  the octets and its options `options_received` of the option area.
* `predicted_seg`: the source and destination ports are the ones the predicted path
  looks the row up with, and `seg_of` answers the predicted path's SEG.SEQ,
  SEG.ACK, control bits, SEG.WND, header length and text length, with the
  decoder's Timestamps.
* `predicted_options_none`: a 20-octet header has no Timestamps and no SACK
  blocks.
* `predicted_options_nop_nop_ts`, `predicted_options_ts_eol_eol`: on the two
  option layouts the predicted path takes (NOP, NOP, Timestamps; Timestamps, EOL,
  EOL) the decoder's Timestamps are the predicted path's TSval and TSecr, and
  there are no SACK blocks.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataTakePredictedDecode

open TcpLayerArrive (ok_inj bind_ok_inv uscalar_lt_iff uscalar_le_iff)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopHandshakeDiscardedHelpers (be32_mod)

/-- What `decode_received` answers when it accepts: the fields of the octets
and the options of the option area, `4 * (octet 12 >> 4)` octets of header. -/
theorem decode_received_ok_parts (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (d : fictionet_proto_tcp.segment.Decoded)
    (h : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d)) :
    20 ≤ bytes.length ∧
    fictionet_proto_tcp.segment.fields bytes = ok d.fields ∧
    ∃ (hl : Usize) (area : Slice U8),
      hl.val = 4 * (bytes.val[12]!.val / 16) ∧ hl.val ≤ bytes.length ∧
      area.val = (bytes.val.drop 20).take (hl.val - 20) ∧
      fictionet_proto_tcp.segment.options_received area = ok d.options := by
  unfold fictionet_proto_tcp.segment.decode_received at h
  by_cases h20 : Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN
  · simp only [h20, ↓reduceIte] at h; cases ok_inj h
  simp only [h20, ↓reduceIte] at h
  have hge : 20 ≤ bytes.length := by
    have : ¬ bytes.length < 20 := by
      simpa [fictionet_proto_tcp.segment.FIXED_LEN_eq, Slice.len_val] using h20
    omega
  obtain ⟨m, hm, h⟩ := bind_ok_inv h
  split at h
  · cases ok_inj h
  obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
  obtain ⟨dof, hdof, h⟩ := bind_ok_inv h
  split at h
  · cases ok_inj h
  rename_i hdof5
  obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
  obtain ⟨hl, hhl, h⟩ := bind_ok_inv h
  split at h
  · cases ok_inj h
  rename_i hlen
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  split at h
  swap
  · cases ok_inj h
  obtain ⟨fs, hfs, h⟩ := bind_ok_inv h
  obtain ⟨area, harea, h⟩ := bind_ok_inv h
  obtain ⟨os, hos, h⟩ := bind_ok_inv h
  have hd := ok_inj h
  simp only [core.result.Result.Ok.injEq] at hd
  subst hd
  have hi3v : i3 = bytes.val[12]! := by
    have h12 : 12 < bytes.val.length := by show 12 < bytes.length; omega
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec bytes 12#usize (by simpa using h12))
    rw [hi3] at hx; obtain rfl := ok_inj hx
    rw [hxv]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h12]
  have hdofv : dof.val = bytes.val[12]!.val / 16 := by
    obtain ⟨y, hy, hyv, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec i3 4#i32 (by decide) (by decide))
    rw [hdof] at hy; obtain rfl := ok_inj hy
    have h4 : (4#i32 : I32).toNat = 4 := by decide
    rw [hyv, Nat.shiftRight_eq_div_pow, h4, hi3v]
  have hi4v : i4.val = dof.val := by
    simp only [lift] at hi4; rw [← ok_inj hi4, UScalar.cast_val_eq]
    have : dof.val < 256 := dof.bv.isLt
    rcases System.Platform.numBits_eq with e | e <;> simp only [UScalarTy.numBits, e] <;>
      exact Nat.mod_eq_of_lt (by omega)
  have hhlv : hl.val = 4 * (bytes.val[12]!.val / 16) := by
    rw [TcpLayerArrive.mul_ok _ _ _ hhl, hi4v, hdofv]; rfl
  have hhl_le : hl.val ≤ bytes.length := by
    have : ¬ bytes.length < hl.val := by
      intro h'; apply hlen; rw [uscalar_lt_iff, Slice.len_val]; exact h'
    omega
  have hhl20 : 20 ≤ hl.val := by
    have : ¬ dof.val < 5 := by intro h'; apply hdof5; rw [uscalar_lt_iff]; exact h'
    rw [hhlv]; rw [hdofv] at this; omega
  refine ⟨hge, hfs, hl, area, hhlv, hhl_le, ?_, hos⟩
  have h' := harea
  simp only [Slice.index_SliceIndexRangeUsizeSliceInst,
    core.slice.index.SliceIndexRangeUsizeSlice.index] at h'
  split at h'
  · rw [← ok_inj h']
    simp only [Slice.slice, Slice.from_val, List.slice, fictionet_proto_tcp.segment.FIXED_LEN_eq]
    show List.take (hl.val - 20) (List.drop 20 bytes.val) = _
    rfl
  · simp at h'

/-- A shift right of a 32-bit word by `k` is its value divided by `2^k`. -/
theorem shr_val (x y : U32) (k : Nat) (hk : k < 32) (j : I32) (hj : IScalar.toNat j = k) (hj0 : 0 ≤ j.val)
    (hj1 : j.val < 32) (h : x >>> j = ok y) : y.val = x.val / 2 ^ k := by
  obtain ⟨z, hz, hzv, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec x j hj0 (by simpa using hj1))
  rw [h] at hz; obtain rfl := ok_inj hz
  rw [hzv, Nat.shiftRight_eq_div_pow, hj]

/-- `decode_received`'s ports are the ones the predicted path reads from the first
word, and `seg_of` answers the predicted path's header fields. -/
theorem predicted_seg (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (d : fictionet_proto_tcp.segment.Decoded)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d))
    (w0 seq_wire ack_wire w3 i1 i3 i4 : U32) (header_len : Usize)
    (hw0 : be32 bytes 0#usize = ok w0) (hsq : be32 bytes 4#usize = ok seq_wire)
    (hak : be32 bytes 8#usize = ok ack_wire) (hw3 : be32 bytes 12#usize = ok w3)
    (hi1 : w0 >>> 16#i32 = ok i1) (hi3 : w3 >>> 28#i32 = ok i3) (hi4 : w3 >>> 16#i32 = ok i4)
    (hhl : UScalar.cast .Usize i3 * 4#usize = ok header_len) :
    d.fields.source_port = UScalar.cast .U16 i1 ∧
    d.fields.destination_port = UScalar.cast .U16 (w0 &&& 65535#u32) ∧
    ∃ (seg : arrive.Seg) (text : Usize),
      arrive.seg_of d (Slice.len bytes) = ok seg ∧ Slice.len bytes - header_len = ok text ∧
      seg = { seq := seq_wire, ack := ack_wire, flags := UScalar.cast .U8 (i4 &&& 255#u32),
              window := UScalar.cast .U16 (w3 &&& 65535#u32), urgent := d.fields.urgent,
              «at» := header_len, text := text,
              stamps := match d.options.timestamps with
                | none => none
                | some t => some (t.value, t.echo) } := by
  obtain ⟨hge, hfs, hl, area, hhlv, hhl_le, -, -⟩ := decode_received_ok_parts net bytes d hdec
  obtain ⟨f, hf, hfok⟩ := ok_of_spec (TcpSegmentRfc.fields_spec bytes hge)
  rw [hfs] at hf; obtain rfl := ok_inj hf
  have hge' : 20 ≤ bytes.val.length := hge
  have hblt : ∀ (k : Nat), (bytes.val[k]! : U8).val < 256 := fun k => (bytes.val[k]! : U8).bv.isLt
  obtain ⟨w0', hw0', hw0v, -⟩ := be32_mod bytes 0#usize 0 rfl (by omega)
  obtain ⟨sq', hsq', hsqv, -⟩ := be32_mod bytes 4#usize 4 rfl (by omega)
  obtain ⟨ak', hak', hakv, -⟩ := be32_mod bytes 8#usize 8 rfl (by omega)
  obtain ⟨w3', hw3', hw3v, -⟩ := be32_mod bytes 12#usize 12 rfl (by omega)
  rw [hw0] at hw0'; obtain rfl := ok_inj hw0'
  rw [hsq] at hsq'; obtain rfl := ok_inj hsq'
  rw [hak] at hak'; obtain rfl := ok_inj hak'
  rw [hw3] at hw3'; obtain rfl := ok_inj hw3'
  simp only [Nat.reduceAdd] at hw0v hsqv hakv hw3v
  have h0 := hblt 0; have h1 := hblt 1; have h2 := hblt 2; have h3 := hblt 3
  have h12 := hblt 12; have h13 := hblt 13; have h14 := hblt 14; have h15 := hblt 15
  have hi1v : i1.val = w0.val / 2 ^ 16 := shr_val w0 i1 16 (by decide) 16#i32 (by decide) (by decide) (by decide) hi1
  have hi3v : i3.val = w3.val / 2 ^ 28 := shr_val w3 i3 28 (by decide) 28#i32 (by decide) (by decide) (by decide) hi3
  have hi4v : i4.val = w3.val / 2 ^ 16 := shr_val w3 i4 16 (by decide) 16#i32 (by decide) (by decide) (by decide) hi4
  have p16 : (2 : Nat) ^ 16 = 65536 := by norm_num
  have p28 : (2 : Nat) ^ 28 = 268435456 := by norm_num
  rw [p16] at hi1v hi4v; rw [p28] at hi3v
  have hsrc := hfok.src; have hdst := hfok.dst; have hseq := hfok.seq; have hack := hfok.ack
  have hoff := hfok.off; have hflg := hfok.flags; have hwin := hfok.win
  rw [TcpSegmentRfc.be16At_tb _ _ (by omega)] at hsrc hdst hwin
  rw [TcpSegmentRfc.be32At_tb _ _ (by omega)] at hseq hack
  rw [TcpSegmentRfc.byteAt_tb _ _ (by omega)] at hoff hflg
  simp only [Nat.reduceAdd] at hsrc hdst hseq hack hwin
  have hsp : d.fields.source_port = UScalar.cast .U16 i1 := by
    apply UScalar.eq_of_val_eq
    rw [hsrc, UScalar.cast_val_eq, hi1v, hw0v]; simp only [UScalarTy.numBits]
    rw [p16]; omega
  have hdp : d.fields.destination_port = UScalar.cast .U16 (w0 &&& 65535#u32) := by
    apply UScalar.eq_of_val_eq
    rw [hdst, UScalar.cast_val_eq, UScalar.val_and]
    change _ = (w0.val &&& (2 ^ 16 - 1)) % 2 ^ 16
    rw [Nat.and_two_pow_sub_one_eq_mod, hw0v, p16]; omega
  have hseq' : d.fields.sequence = seq_wire := UScalar.eq_of_val_eq (by rw [hseq, hsqv]; ring)
  have hack' : d.fields.acknowledgment = ack_wire := UScalar.eq_of_val_eq (by rw [hack, hakv]; ring)
  have hflg' : d.fields.flags = UScalar.cast .U8 (i4 &&& 255#u32) := by
    apply UScalar.eq_of_val_eq
    rw [hflg, UScalar.cast_val_eq, UScalar.val_and]
    change _ = (i4.val &&& (2 ^ 8 - 1)) % 2 ^ 8
    rw [Nat.and_two_pow_sub_one_eq_mod, hi4v, hw3v]; omega
  have hwin' : d.fields.window = UScalar.cast .U16 (w3 &&& 65535#u32) := by
    apply UScalar.eq_of_val_eq
    rw [hwin, UScalar.cast_val_eq, UScalar.val_and]
    change _ = (w3.val &&& (2 ^ 16 - 1)) % 2 ^ 16
    rw [Nat.and_two_pow_sub_one_eq_mod, hw3v, p16]; omega
  refine ⟨hsp, hdp, ?_⟩
  have hdo_cast : (UScalar.cast .Usize d.fields.data_offset).val = bytes.val[12]!.val / 16 := by
    rw [UScalar.cast_val_eq, hoff]
    rcases System.Platform.numBits_eq with e | e <;> simp only [UScalarTy.numBits, e] <;>
      exact Nat.mod_eq_of_lt (by omega)
  have hi3c : (UScalar.cast .Usize i3).val = bytes.val[12]!.val / 16 := by
    rw [UScalar.cast_val_eq, hi3v, hw3v]
    have e32 : (2 : Nat) ^ 32 = 4294967296 := by norm_num
    have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
    rcases System.Platform.numBits_eq with e | e <;> simp only [UScalarTy.numBits, e, e32, e64] <;>
      (rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hhlv' : header_len.val = 4 * (bytes.val[12]!.val / 16) := by
    rw [TcpLayerArrive.mul_ok _ _ _ hhl, hi3c]; simp; ring
  obtain ⟨at', hat', hatv⟩ := ok_of_spec (UScalar.mul_spec (x := 4#usize)
    (y := UScalar.cast .Usize d.fields.data_offset) (by
      rw [hdo_cast]; have : (4#usize : Usize).val = 4 := rfl
      rw [this, TcpLayerTopDataRing.usize_max_eq]
      have : 64 ≤ Usize.max := by
        rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
      omega))
  have hat_eq : at' = header_len := UScalar.eq_of_val_eq (by
    rw [hatv, hhlv', hdo_cast]; rfl)
  have hhl_le' : header_len.val ≤ (Slice.len bytes).val := by
    rw [Slice.len_val, hhlv']; rw [hhlv] at hhl_le; exact hhl_le
  obtain ⟨text, htext, -⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len bytes) (y := header_len) hhl_le')
  have hat_mul : 4#usize * UScalar.cast .Usize d.fields.data_offset = ok header_len := by
    rw [hat', hat_eq]
  have hstamps : TcpEffect.segStamps d.options =
      (match d.options.timestamps with | none => none | some t => some (t.value, t.echo)) := by
    unfold TcpEffect.segStamps
    cases d.options.timestamps <;> rfl
  refine ⟨_, text, ?_, htext, rfl⟩
  rw [← hseq', ← hack', ← hflg', ← hwin', ← hstamps]
  exact (TcpEffect.seg_of_effect d (Slice.len bytes) _).mpr (.mk hat_mul htext)

/-! ## The option area -/

/-- A summary that represents no options has no Timestamps and no SACK blocks. -/
theorem rep_nil (o : fictionet_proto_tcp.segment.Summary) (h : TcpSegmentRfc.Rep o []) :
    o.timestamps = none ∧ o.sack_len = 0#u8 := by
  have hts := h.ts
  have hsk := h.sack
  simp only [List.filterMap_nil, List.head?_nil, Option.map_eq_none_iff] at hts
  simp only [List.filterMap_nil, List.flatten_nil, List.map_eq_nil_iff, List.take_eq_nil_iff] at hsk
  refine ⟨hts, ?_⟩
  have hlen : o.sack.val.length = 4 := o.sack.property
  rcases hsk with h0 | h0
  · exact UScalar.eq_of_val_eq (by rw [h0]; rfl)
  · rw [h0] at hlen; cases hlen

/-- A summary that represents exactly one Timestamps option holds its values
and no SACK blocks. -/
theorem rep_ts (o : fictionet_proto_tcp.segment.Summary) (v e : UInt32)
    (h : TcpSegmentRfc.Rep o [.timestamps v e]) :
    ∃ t, o.timestamps = some t ∧ UInt32.ofNat t.value.val = v ∧ UInt32.ofNat t.echo.val = e ∧
      o.sack_len = 0#u8 := by
  have hts := h.ts
  have hsk := h.sack
  simp only [List.filterMap_cons, TcpSegmentRfc.tsOf, List.filterMap_nil, List.head?_cons] at hts
  simp only [List.filterMap_cons, TcpSegmentRfc.sackOf, List.filterMap_nil, List.flatten_nil,
    List.map_eq_nil_iff, List.take_eq_nil_iff] at hsk
  obtain ⟨t, ht, htp⟩ := Option.map_eq_some_iff.mp hts
  simp only [TcpSegmentRfc.tsPair, Prod.mk.injEq] at htp
  have hlen : o.sack.val.length = 4 := o.sack.property
  refine ⟨t, ht, htp.1, htp.2, ?_⟩
  rcases hsk with h0 | h0
  · exact UScalar.eq_of_val_eq (by rw [h0]; rfl)
  · rw [h0] at hlen; cases hlen

/-- The decoder's options of a 20-octet header: no Timestamps, no SACK blocks. -/
theorem predicted_options_none (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (d : fictionet_proto_tcp.segment.Decoded)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d))
    (hdo : bytes.val[12]!.val / 16 = 5) :
    d.options.timestamps = none ∧ d.options.sack_len = 0#u8 := by
  obtain ⟨hge, -, hl, area, hhlv, hhl_le, harea, hos⟩ := decode_received_ok_parts net bytes d hdec
  have hal : area.val = [] := by rw [harea, hhlv, hdo]; simp
  obtain ⟨o, ho, os, htol, hrep⟩ := ok_of_spec
    (TcpSegmentRfc.options_received_spec area (by show area.val.length ≤ 40; rw [hal]; simp))
  rw [hos] at ho; obtain rfl := ok_inj ho
  rw [hal] at htol
  have hos_nil : os = [] := by cases htol; rfl
  subst hos_nil
  exact rep_nil _ hrep

theorem parseOptions_nop_nop_ts_eq (a b c d e f g h : UInt8) :
    TcpProtoSpec.parseOptions [1, 1, 8, 10, a, b, c, d, e, f, g, h] =
      .ok [.timestamps (UInt32.ofNat (TcpProtoSpec.be32At [a, b, c, d, e, f, g, h] 0))
        (UInt32.ofNat (TcpProtoSpec.be32At [a, b, c, d, e, f, g, h] 4))] := by
  simp [TcpProtoSpec.parseOptions, TcpProtoSpec.kindEol, TcpProtoSpec.kindNop,
    TcpProtoSpec.wrongLength, TcpProtoSpec.lengthRule, TcpProtoSpec.kindMss,
    TcpProtoSpec.kindWindowScale, TcpProtoSpec.kindSackPermitted,
    TcpProtoSpec.kindTimestamps, TcpProtoSpec.kindSack, TcpProtoSpec.decodeOption]

theorem parseOptions_ts_eol_eol_eq (a b c d e f g h : UInt8) :
    TcpProtoSpec.parseOptions [8, 10, a, b, c, d, e, f, g, h, 0, 0] =
      .ok [.timestamps (UInt32.ofNat (TcpProtoSpec.be32At [a, b, c, d, e, f, g, h] 0))
        (UInt32.ofNat (TcpProtoSpec.be32At [a, b, c, d, e, f, g, h] 4))] := by
  simp [TcpProtoSpec.parseOptions, TcpProtoSpec.kindEol, TcpProtoSpec.kindNop,
    TcpProtoSpec.wrongLength, TcpProtoSpec.lengthRule, TcpProtoSpec.kindMss,
    TcpProtoSpec.kindWindowScale, TcpProtoSpec.kindSackPermitted,
    TcpProtoSpec.kindTimestamps, TcpProtoSpec.kindSack, TcpProtoSpec.decodeOption]

/-- The spec's big-endian words of eight octets of the translation. -/
theorem be32At_eight (x0 x1 x2 x3 x4 x5 x6 x7 : U8) :
    TcpProtoSpec.be32At (TcpSegmentRfc.tb [x0, x1, x2, x3, x4, x5, x6, x7]) 0 =
      x0.val * 16777216 + x1.val * 65536 + x2.val * 256 + x3.val ∧
    TcpProtoSpec.be32At (TcpSegmentRfc.tb [x0, x1, x2, x3, x4, x5, x6, x7]) 4 =
      x4.val * 16777216 + x5.val * 65536 + x6.val * 256 + x7.val := by
  have l8 : (TcpSegmentRfc.tb [x0, x1, x2, x3, x4, x5, x6, x7]).length = 8 := by
    simp [TcpSegmentRfc.tb]
  constructor
  · rw [TcpSegmentRfc.be32At_tb _ _ (by simp)]; simp; ring
  · rw [TcpSegmentRfc.be32At_tb _ _ (by simp)]; simp; ring

/-- A 32-bit word whose value is that of a natural number below `2^32`, read
back through `UInt32.ofNat`. -/
theorem u32_of_ofNat (t o : U32) (n : Nat) (hn : o.val = n)
    (h : UInt32.ofNat t.val = UInt32.ofNat n) : t = o := by
  apply UScalar.eq_of_val_eq
  have ht : t.val < 4294967296 := t.bv.isLt
  have ho : o.val < 4294967296 := o.bv.isLt
  have := congrArg UInt32.toNat h
  simp only [UInt32.toNat_ofNat'] at this
  rw [hn]; rw [hn] at ho
  have e : (2 : Nat) ^ 32 = 4294967296 := by norm_num
  rw [e, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt ho] at this
  exact this

/-- On the NOP, NOP, Timestamps layout (the first option word `0x0101080a`)
the decoder's Timestamps are the second and third option words, with no SACK
blocks. -/
theorem predicted_options_nop_nop_ts (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (d : fictionet_proto_tcp.segment.Decoded)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d))
    (hdo : bytes.val[12]!.val / 16 = 8) (o0 o11 o2 : U32)
    (ho0 : be32 bytes 20#usize = ok o0) (ho11 : be32 bytes 24#usize = ok o11)
    (ho2 : be32 bytes 28#usize = ok o2) (hts : o0 = 16844810#u32) :
    (match d.options.timestamps with
      | none => none
      | some t => some (t.value, t.echo)) = some (o11, o2) ∧ d.options.sack_len = 0#u8 := by
  obtain ⟨hge, -, hl, area, hhlv, hhl_le, harea, hos⟩ := decode_received_ok_parts net bytes d hdec
  have h32 : 32 ≤ bytes.val.length := by rw [hhlv, hdo] at hhl_le; exact hhl_le
  have hblt : ∀ (k : Nat), (bytes.val[k]! : U8).val < 256 := fun k => (bytes.val[k]! : U8).bv.isLt
  have hal : area.val = [bytes.val[20]!, bytes.val[21]!, bytes.val[22]!, bytes.val[23]!,
      bytes.val[24]!, bytes.val[25]!, bytes.val[26]!, bytes.val[27]!, bytes.val[28]!,
      bytes.val[29]!, bytes.val[30]!, bytes.val[31]!] := by
    rw [harea, hhlv, hdo]
    exact TcpLayerTopHandshakeDiscardedHelpers.list_drop20_take12 bytes.val h32
  obtain ⟨o0', ho0', ho0v, -⟩ := be32_mod bytes 20#usize 20 rfl (by show 24 ≤ bytes.val.length; omega)
  obtain ⟨o11', ho11', ho11v, -⟩ := be32_mod bytes 24#usize 24 rfl (by show 28 ≤ bytes.val.length; omega)
  obtain ⟨o2', ho2', ho2v, -⟩ := be32_mod bytes 28#usize 28 rfl (by show 32 ≤ bytes.val.length; omega)
  rw [ho0] at ho0'; obtain rfl := ok_inj ho0'
  rw [ho11] at ho11'; obtain rfl := ok_inj ho11'
  rw [ho2] at ho2'; obtain rfl := ok_inj ho2'
  simp only [Nat.reduceAdd] at ho0v ho11v ho2v
  have ho0_c : o0.val = 16844810 := by rw [hts]; rfl
  have h20 := hblt 20; have h21 := hblt 21; have h22 := hblt 22; have h23 := hblt 23
  have e0 : bytes.val[20]!.val = 1 := by omega
  have e1 : bytes.val[21]!.val = 1 := by omega
  have e2 : bytes.val[22]!.val = 8 := by omega
  have e3 : bytes.val[23]!.val = 10 := by omega
  obtain ⟨o, ho, os, htol, hrep⟩ := ok_of_spec
    (TcpSegmentRfc.options_received_spec area (by show area.val.length ≤ 40; rw [hal]; simp))
  rw [hos] at ho; obtain rfl := ok_inj ho
  have htb : TcpSegmentRfc.tb area.val =
      [1, 1, 8, 10, UInt8.ofNat bytes.val[24]!.val, UInt8.ofNat bytes.val[25]!.val,
        UInt8.ofNat bytes.val[26]!.val, UInt8.ofNat bytes.val[27]!.val,
        UInt8.ofNat bytes.val[28]!.val, UInt8.ofNat bytes.val[29]!.val,
        UInt8.ofNat bytes.val[30]!.val, UInt8.ofNat bytes.val[31]!.val] := by
    rw [hal]; simp only [TcpSegmentRfc.tb, List.map_cons, List.map_nil, e0, e1, e2, e3]; rfl
  rw [htb] at htol
  have hpar := parseOptions_nop_nop_ts_eq
    (UInt8.ofNat bytes.val[24]!.val) (UInt8.ofNat bytes.val[25]!.val)
    (UInt8.ofNat bytes.val[26]!.val) (UInt8.ofNat bytes.val[27]!.val)
    (UInt8.ofNat bytes.val[28]!.val) (UInt8.ofNat bytes.val[29]!.val)
    (UInt8.ofNat bytes.val[30]!.val) (UInt8.ofNat bytes.val[31]!.val)
  have hos_eq := TcpProtoSpec.Wire.tolerated_unique htol _ hpar
  subst hos_eq
  obtain ⟨t, htt, hv, he, hsl⟩ := rep_ts d.options _ _ hrep
  obtain ⟨b0, b4⟩ := be32At_eight bytes.val[24]! bytes.val[25]! bytes.val[26]! bytes.val[27]!
    bytes.val[28]! bytes.val[29]! bytes.val[30]! bytes.val[31]!
  simp only [TcpSegmentRfc.tb, List.map_cons, List.map_nil] at b0 b4
  rw [b0] at hv; rw [b4] at he
  have hval : t.value = o11 := u32_of_ofNat t.value o11 _ ho11v hv
  have hech : t.echo = o2 := u32_of_ofNat t.echo o2 _ ho2v he
  refine ⟨?_, hsl⟩
  rw [htt]; dsimp only; rw [hval, hech]

/-- The low half of one 32-bit word and the high half of the next, joined. -/
theorem join_halves (x y hi lo : U32) (j : I32) (hj : IScalar.toNat j = 16) (hj0 : 0 ≤ j.val)
    (hj1 : j.val < 32) (hhi : x <<< j = ok hi) (hlo : y >>> j = ok lo) :
    (hi ||| lo).val = (x.val % 65536) * 65536 + y.val / 65536 := by
  obtain ⟨a, ha, hav, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec (size := UScalar.size .U32)
    x j hj0 (by simpa using hj1) rfl)
  rw [hhi] at ha; obtain rfl := ok_inj ha
  have hlov : lo.val = y.val / 2 ^ 16 := shr_val y lo 16 (by decide) j hj hj0 hj1 hlo
  have hx : x.val < 4294967296 := x.bv.isLt
  have hy : y.val < 4294967296 := y.bv.isLt
  have p16 : (2 : Nat) ^ 16 = 65536 := by norm_num
  have hsz : UScalar.size .U32 = 4294967296 := by rw [UScalar.size_UScalarTyU32, U32.size, U32.numBits]; norm_num
  rw [UScalar.val_or, hav, hlov, hj, hsz, p16, Nat.shiftLeft_eq, p16]
  have hm : x.val * 65536 % 4294967296 = (x.val % 65536) <<< 16 := by
    rw [Nat.shiftLeft_eq, p16]; omega
  have hlt : y.val / 65536 < 2 ^ 16 := by rw [p16]; omega
  rw [hm, ← Nat.shiftLeft_add_eq_or_of_lt hlt, Nat.shiftLeft_eq, p16]

/-- On the Timestamps, EOL, EOL layout (the first option word's high half
`0x080a`, the last word's low half zero) the decoder's Timestamps are the
predicted path's words joined across the option words, with no SACK blocks. -/
theorem predicted_options_ts_eol_eol (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (d : fictionet_proto_tcp.segment.Decoded)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d))
    (hdo : bytes.val[12]!.val / 16 = 8) (o0 o11 o2 i22 i24 i25 i27 i28 : U32)
    (ho0 : be32 bytes 20#usize = ok o0) (ho11 : be32 bytes 24#usize = ok o11)
    (ho2 : be32 bytes 28#usize = ok o2)
    (hi22 : o0 >>> 16#i32 = ok i22) (hc : ((i22 = 2058#u32) && (UScalar.cast .U16 o2 = 0#u16)) = true)
    (hi24 : o0 <<< 16#i32 = ok i24) (hi25 : o11 >>> 16#i32 = ok i25)
    (hi27 : o11 <<< 16#i32 = ok i27) (hi28 : o2 >>> 16#i32 = ok i28) :
    (match d.options.timestamps with
      | none => none
      | some t => some (t.value, t.echo)) = some (i24 ||| i25, i27 ||| i28) ∧
      d.options.sack_len = 0#u8 := by
  obtain ⟨hge, -, hl, area, hhlv, hhl_le, harea, hos⟩ := decode_received_ok_parts net bytes d hdec
  have h32 : 32 ≤ bytes.val.length := by rw [hhlv, hdo] at hhl_le; exact hhl_le
  have hblt : ∀ (k : Nat), (bytes.val[k]! : U8).val < 256 := fun k => (bytes.val[k]! : U8).bv.isLt
  have hal : area.val = [bytes.val[20]!, bytes.val[21]!, bytes.val[22]!, bytes.val[23]!,
      bytes.val[24]!, bytes.val[25]!, bytes.val[26]!, bytes.val[27]!, bytes.val[28]!,
      bytes.val[29]!, bytes.val[30]!, bytes.val[31]!] := by
    rw [harea, hhlv, hdo]
    exact TcpLayerTopHandshakeDiscardedHelpers.list_drop20_take12 bytes.val h32
  obtain ⟨o0', ho0', ho0v, -⟩ := be32_mod bytes 20#usize 20 rfl (by show 24 ≤ bytes.val.length; omega)
  obtain ⟨o11', ho11', ho11v, -⟩ := be32_mod bytes 24#usize 24 rfl (by show 28 ≤ bytes.val.length; omega)
  obtain ⟨o2', ho2', ho2v, -⟩ := be32_mod bytes 28#usize 28 rfl (by show 32 ≤ bytes.val.length; omega)
  rw [ho0] at ho0'; obtain rfl := ok_inj ho0'
  rw [ho11] at ho11'; obtain rfl := ok_inj ho11'
  rw [ho2] at ho2'; obtain rfl := ok_inj ho2'
  simp only [Nat.reduceAdd] at ho0v ho11v ho2v
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hi22v : i22.val = o0.val / 65536 := by
    rw [shr_val o0 i22 16 (by decide) 16#i32 (by decide) (by decide) (by decide) hi22]; norm_num
  have hc1 : i22.val = 2058 := by rw [hc.1]; rfl
  have hc2 : (UScalar.cast .U16 o2).val = 0 := by rw [hc.2]; rfl
  rw [UScalar.cast_val_eq] at hc2; simp only [UScalarTy.numBits] at hc2
  rw [show (2 : Nat) ^ 16 = 65536 by norm_num] at hc2
  have h20 := hblt 20; have h21 := hblt 21; have h22 := hblt 22; have h23 := hblt 23
  have h24 := hblt 24; have h25 := hblt 25; have h26 := hblt 26; have h27 := hblt 27
  have h28 := hblt 28; have h29 := hblt 29; have h30 := hblt 30; have h31 := hblt 31
  have e0 : bytes.val[20]!.val = 8 := by omega
  have e1 : bytes.val[21]!.val = 10 := by omega
  have e10 : bytes.val[30]!.val = 0 := by omega
  have e11 : bytes.val[31]!.val = 0 := by omega
  obtain ⟨o, ho, os, htol, hrep⟩ := ok_of_spec
    (TcpSegmentRfc.options_received_spec area (by show area.val.length ≤ 40; rw [hal]; simp))
  rw [hos] at ho; obtain rfl := ok_inj ho
  have htb : TcpSegmentRfc.tb area.val =
      [8, 10, UInt8.ofNat bytes.val[22]!.val, UInt8.ofNat bytes.val[23]!.val,
        UInt8.ofNat bytes.val[24]!.val, UInt8.ofNat bytes.val[25]!.val,
        UInt8.ofNat bytes.val[26]!.val, UInt8.ofNat bytes.val[27]!.val,
        UInt8.ofNat bytes.val[28]!.val, UInt8.ofNat bytes.val[29]!.val, 0, 0] := by
    rw [hal]; simp only [TcpSegmentRfc.tb, List.map_cons, List.map_nil, e0, e1, e10, e11]; rfl
  rw [htb] at htol
  have hpar := parseOptions_ts_eol_eol_eq
    (UInt8.ofNat bytes.val[22]!.val) (UInt8.ofNat bytes.val[23]!.val)
    (UInt8.ofNat bytes.val[24]!.val) (UInt8.ofNat bytes.val[25]!.val)
    (UInt8.ofNat bytes.val[26]!.val) (UInt8.ofNat bytes.val[27]!.val)
    (UInt8.ofNat bytes.val[28]!.val) (UInt8.ofNat bytes.val[29]!.val)
  have hos_eq := TcpProtoSpec.Wire.tolerated_unique htol _ hpar
  subst hos_eq
  obtain ⟨t, htt, hv, he, hsl⟩ := rep_ts d.options _ _ hrep
  obtain ⟨b0, b4⟩ := be32At_eight bytes.val[22]! bytes.val[23]! bytes.val[24]! bytes.val[25]!
    bytes.val[26]! bytes.val[27]! bytes.val[28]! bytes.val[29]!
  simp only [TcpSegmentRfc.tb, List.map_cons, List.map_nil] at b0 b4
  rw [b0] at hv; rw [b4] at he
  have hj := join_halves o0 o11 i24 i25 16#i32 (by decide) (by decide) (by decide) hi24 hi25
  have hj2 := join_halves o11 o2 i27 i28 16#i32 (by decide) (by decide) (by decide) hi27 hi28
  have hval : t.value = i24 ||| i25 := u32_of_ofNat t.value _ _
    (by rw [hj, ho0v, ho11v]; omega) hv
  have hech : t.echo = i27 ||| i28 := u32_of_ofNat t.echo _ _
    (by rw [hj2, ho11v, ho2v]; omega) he
  refine ⟨?_, hsl⟩
  rw [htt]; dsimp only; rw [hval, hech]

end TcpLayerTopDataTakePredictedDecode

#print axioms TcpLayerTopDataTakePredictedDecode.decode_received_ok_parts
#print axioms TcpLayerTopDataTakePredictedDecode.predicted_seg
#print axioms TcpLayerTopDataTakePredictedDecode.predicted_options_none
#print axioms TcpLayerTopDataTakePredictedDecode.predicted_options_nop_nop_ts
#print axioms TcpLayerTopDataTakePredictedDecode.predicted_options_ts_eol_eol
