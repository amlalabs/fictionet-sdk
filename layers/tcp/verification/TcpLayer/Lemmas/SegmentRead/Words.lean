import TcpLayer.Lemmas.Data.Take.Predicted.Decode
import TcpLayer.Lemmas.Handshake.DiscardedHelpers.PredictedOptionsSpec
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpSegmentRfc
import TcpLayer.Inv.TopInv.OfFrame

/-! # The header words of a segment with ACK alone among the flags and no options

What `take` and header prediction read from the first 20 octets: the ports, SEQ, ACK, the
data offset (5), the flags and the window; what the RFC decoder checked; and the checksum sum
over the header words and the text. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopDataTakePredictedDecode (shr_val)
open TcpLayerTopHandshakeDiscardedHelpers

set_option autoImplicit false

namespace TcpLayerSegmentRead

/-- The header length of a data offset of 5. -/
theorem five_words : (5#usize : Usize) * 4#usize = ok 20#usize := by
  obtain ⟨n, run, value⟩ := ok_of_spec (UScalar.mul_spec (x := 5#usize) (y := 4#usize) (by scalar_tac))
  rw [run, show n = 20#usize from UScalar.eq_of_val_eq value]

/-- The header words of the segment, as `take` and header prediction read them. -/
structure HeaderWords (bytes : Slice U8) (sp dp window : U16) (seqWire ackWire w0 w3 w4 i1 i3 i4 : U32) :
    Prop where
  w0_ok : be32 bytes 0#usize = ok w0
  seq_ok : be32 bytes 4#usize = ok seqWire
  ack_ok : be32 bytes 8#usize = ok ackWire
  w3_ok : be32 bytes 12#usize = ok w3
  w4_ok : be32 bytes 16#usize = ok w4
  i1_ok : w0 >>> 16#i32 = ok i1
  i3_ok : w3 >>> 28#i32 = ok i3
  i4_ok : w3 >>> 16#i32 = ok i4
  source : UScalar.cast .U16 i1 = sp
  destination : UScalar.cast .U16 (w0 &&& 65535#u32) = dp
  offset : UScalar.cast .Usize i3 = 5#usize
  flags : UScalar.cast .U8 (i4 &&& 255#u32) &&& (arrive.SYN ||| arrive.RST ||| arrive.FIN |||
    arrive.URG ||| arrive.ECE ||| arrive.CWR ||| arrive.ACK) = arrive.ACK
  window_eq : UScalar.cast .U16 (w3 &&& 65535#u32) = window
  noSyn : ∃ f : U8, Slice.index_usize bytes 13#usize = ok f ∧ f &&& arrive.SYN = 0#u8

theorem shift_ok (x : U32) (j : I32) (low : 0 ≤ j.val) (high : j.val < 32) :
    ∃ y, x >>> j = ok y := by
  obtain ⟨y, run, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec x j low (by simpa using high))
  exact ⟨y, run⟩

/-- Octet 13 with ACK alone, PSH aside, is 16 or 24. -/
theorem ack_octet {n : Nat} {psh : Bool} (small : n < 256)
    (flags : TcpProtoSpec.Flags.ofNat n =
      { cwr := false, ece := false, urg := false, ack := true, psh := psh, rst := false, syn := false,
        fin := false }) : n = 16 ∨ n = 24 := by
  simp only [TcpProtoSpec.Flags.ofNat, TcpProtoSpec.Flags.mk.injEq, Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq, decide_eq_false_iff_not] at flags
  omega

/-- What the decoder of the RFC accepted: the header it read, the checks it passed, and the
data after the header. -/
theorem decoded_parts {net : TcpProtoSpec.Network} {bs : TcpProtoSpec.Bytes}
    {seg : TcpProtoSpec.Segment} (run : TcpProtoSpec.decode net bs = .ok seg) :
    seg.header = TcpProtoSpec.parseHeader bs ∧ bs.length ≤ TcpProtoSpec.maxSegmentLen net ∧
      5 ≤ (TcpProtoSpec.parseHeader bs).dataOffset ∧
      4 * (TcpProtoSpec.parseHeader bs).dataOffset ≤ bs.length ∧ TcpProtoSpec.checksumOk net bs = true ∧
      seg.data = TcpProtoSpec.payload bs := by
  unfold TcpProtoSpec.decode at run
  split at run
  · cases run
  split at run
  · cases run
  dsimp only at run
  split at run
  · cases run
  split at run
  · cases run
  split at run
  · cases run
  rename_i sum
  split at run
  · cases run
  · cases run
    refine ⟨rfl, by omega, by omega, by omega, ?_, rfl⟩
    simpa using sum

/-- The header words of a segment with ACK alone among the flags, a 20-octet header and text
`text` after it. -/
theorem data_words {net : fictionet_proto_tcp.segment.Network} {sp dp window : U16} {bytes : Slice U8}
    {text : List U8} {seqWire ackWire : U32} {seg : TcpProtoSpec.Segment} {psh : Bool}
    (dec : TcpProtoSpec.decode (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = .ok seg)
    (src : seg.header.srcPort.toNat = sp.val) (dst : seg.header.dstPort.toNat = dp.val)
    (flg : seg.header.flags = { cwr := false, ece := false, urg := false, ack := true, psh := psh,
                                rst := false, syn := false, fin := false })
    (data : seg.data.map (fun x => x.toNat) = text.map (fun x => x.val))
    (win : seg.header.window.toNat = window.val)
    (sq : seg.header.seq.toNat = seqWire.val) (ak : seg.header.ack.toNat = ackWire.val)
    (size : bytes.length = 20 + text.length) :
    ∃ w0 w3 w4 i1 i3 i4, HeaderWords bytes sp dp window seqWire ackWire w0 w3 w4 i1 i3 i4 ∧
      bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) ∧
      TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = true ∧
      text = bytes.val.drop 20 := by
  obtain ⟨head, long, low, high, sum, payload⟩ := decoded_parts dec
  have dataEq := data
  rw [payload] at dataEq
  unfold TcpProtoSpec.payload TcpProtoSpec.headerLen at dataEq
  have len : bytes.val.length = 20 + text.length := size
  have dataLen : seg.data.length = text.length := by
    have := congrArg List.length data; simpa using this
  rw [payload] at dataLen
  unfold TcpProtoSpec.payload TcpProtoSpec.headerLen at dataLen
  rw [List.length_drop, TcpSegmentRfc.tb_length] at dataLen
  rw [TcpSegmentRfc.tb_length] at long high
  rw [head] at src dst flg win sq ak
  simp only [TcpProtoSpec.parseHeader, UInt16.toNat_ofNat', UInt32.toNat_ofNat'] at src dst flg win sq ak low high
  rw [TcpSegmentRfc.be16At_tb _ _ (by omega)] at src dst win
  rw [TcpSegmentRfc.be32At_tb _ _ (by omega)] at sq ak
  rw [TcpSegmentRfc.byteAt_tb _ _ (by omega)] at low high flg
  rw [TcpSegmentRfc.byteAt_tb _ _ (by omega)] at dataLen
  rw [TcpSegmentRfc.byteAt_tb _ _ (by omega)] at dataEq
  simp only [Nat.reduceAdd] at src dst win sq ak
  have small : ∀ k : Nat, (bytes.val[k]! : U8).val < 256 := fun k => (bytes.val[k]! : U8).bv.isLt
  have s0 := small 0; have s1 := small 1; have s2 := small 2; have s3 := small 3
  have s4 := small 4; have s5 := small 5; have s6 := small 6; have s7 := small 7
  have s8 := small 8; have s9 := small 9; have s10 := small 10; have s11 := small 11
  have s12 := small 12; have s13 := small 13; have s14 := small 14; have s15 := small 15
  obtain ⟨w0, h0, v0, -⟩ := be32_mod bytes 0#usize 0 rfl (by omega)
  obtain ⟨w1, h1, v1, -⟩ := be32_mod bytes 4#usize 4 rfl (by omega)
  obtain ⟨w2, h2, v2, -⟩ := be32_mod bytes 8#usize 8 rfl (by omega)
  obtain ⟨w3, h3, v3, -⟩ := be32_mod bytes 12#usize 12 rfl (by omega)
  obtain ⟨w4, h4, -, -⟩ := be32_mod bytes 16#usize 16 rfl (by omega)
  simp only [Nat.reduceAdd] at v0 v1 v2 v3
  obtain ⟨i1, r1⟩ := shift_ok w0 16#i32 (by decide) (by decide)
  obtain ⟨i3, r3⟩ := shift_ok w3 28#i32 (by decide) (by decide)
  obtain ⟨i4, r4⟩ := shift_ok w3 16#i32 (by decide) (by decide)
  have e1 : i1.val = w0.val / 2 ^ 16 := shr_val w0 i1 16 (by decide) 16#i32 (by decide) (by decide) (by decide) r1
  have e3 : i3.val = w3.val / 2 ^ 28 := shr_val w3 i3 28 (by decide) 28#i32 (by decide) (by decide) (by decide) r3
  have e4 : i4.val = w3.val / 2 ^ 16 := shr_val w3 i4 16 (by decide) 16#i32 (by decide) (by decide) (by decide) r4
  have p16 : (2 : Nat) ^ 16 = 65536 := by norm_num
  have p28 : (2 : Nat) ^ 28 = 268435456 := by norm_num
  have p32 : (2 : Nat) ^ 32 = 4294967296 := by norm_num
  rw [p16] at e1 e4 src dst win
  rw [p28] at e3
  rw [p32] at sq ak
  obtain rfl : w1 = seqWire := UScalar.eq_of_val_eq (by omega)
  obtain rfl : w2 = ackWire := UScalar.eq_of_val_eq (by omega)
  have octet := ack_octet s13 flg
  have flagVal : (UScalar.cast .U8 (i4 &&& 255#u32)).val = bytes.val[13]!.val := by
    rw [UScalar.cast_val_eq, UScalar.val_and]
    change (i4.val &&& (2 ^ 8 - 1)) % 2 ^ 8 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, e4, v3]
    omega
  have twenty : 4 * (bytes.val[12]!.val / 16) = 20 := by omega
  rw [twenty, ← TcpSegmentRfc.tb_drop] at dataEq
  have textEq : text = bytes.val.drop 20 := by
    have inj : Function.Injective (fun x : U8 => x.val) := fun a b e => UScalar.eq_of_val_eq e
    apply (List.map_injective_iff.mpr inj)
    rw [← dataEq]
    simp only [TcpSegmentRfc.tb, List.map_map]
    apply List.map_congr_left
    intro x _
    have : x.val < 256 := x.bv.isLt
    simp [Nat.mod_eq_of_lt this]
  refine ⟨w0, w3, w4, i1, i3, i4, ⟨h0, h1, h2, h3, h4, r1, r3, r4, ?_, ?_, ?_, ?_, ?_, ?_⟩, long, sum, textEq⟩
  · apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, e1, v0]
    simp only [UScalarTy.numBits]
    rw [p16]; omega
  · apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, UScalar.val_and]
    change (w0.val &&& (2 ^ 16 - 1)) % 2 ^ 16 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, v0, p16]; omega
  · apply UScalar.eq_of_val_eq
    have five : i3.val = 5 := by omega
    rw [UScalar.cast_val_eq, five]
    rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
  · rw [arrive.ACK_eq, arrive.SYN_eq, arrive.RST_eq, arrive.FIN_eq, arrive.URG_eq, arrive.ECE_eq, arrive.CWR_eq]
    rcases octet with e | e
    · rw [show UScalar.cast .U8 (i4 &&& 255#u32) = 16#u8 from UScalar.eq_of_val_eq (flagVal.trans e)]
      decide
    · rw [show UScalar.cast .U8 (i4 &&& 255#u32) = 24#u8 from UScalar.eq_of_val_eq (flagVal.trans e)]
      decide
  · apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, UScalar.val_and]
    change (w3.val &&& (2 ^ 16 - 1)) % 2 ^ 16 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, v3, p16]; omega
  · have inside : 13 < bytes.val.length := by omega
    obtain ⟨f, run, fv⟩ := ok_of_spec (Slice.index_usize_spec bytes 13#usize (by simpa using inside))
    have fe : f = bytes.val[13]! := by
      rw [fv]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem inside]
    refine ⟨f, run, ?_⟩
    rw [arrive.SYN_eq]
    rcases octet with e | e
    · rw [show f = 16#u8 from UScalar.eq_of_val_eq (by rw [fe]; exact e)]
      decide
    · rw [show f = 24#u8 from UScalar.eq_of_val_eq (by rw [fe]; exact e)]
      decide

/-- Header prediction's sum over the pseudo-header and the header words, then over the text,
folds to zero on a segment whose checksum the RFC decoder passed. -/
theorem data_sum {Bf Rn : Type} {b : conn.Conn Bf Rn} {net : fictionet_proto_tcp.segment.Network}
    {sp dp window : U16} {bytes : Slice U8} {seqWire ackWire w0 w3 w4 i1 i3 i4 : U32}
    (ends : TcpLayerTopHandshakeSpecs.MatchesPeerConn b net sp dp)
    (tx : TcpLayerTopInv.TxChecksumAndMtuOk b) (header : 20 ≤ bytes.length)
    (words : HeaderWords bytes sp dp window seqWire ackWire w0 w3 w4 i1 i3 i4)
    (long : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net))
    (good : TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = true) :
    ∃ i20 i22 i24 i26 i28 total sum,
      b.incarnation.tx_base_sum + UScalar.cast .U64 (Slice.len bytes) = ok i20 ∧
      i20 + core.convert.num.FromU64U32.from seqWire = ok i22 ∧
      i22 + core.convert.num.FromU64U32.from ackWire = ok i24 ∧
      i24 + core.convert.num.FromU64U32.from w3 = ok i26 ∧
      i26 + core.convert.num.FromU64U32.from w4 = ok i28 ∧
      i28 + 0#u64 = ok total ∧
      fictionet_codec.checksum.Internet.of_total total = ok sum ∧
      fictionet_codec.checksum.Internet.value ((bytes.val.drop 20).foldl CodecMeaning.ibyte sum) =
        ok 0#u16 := by
  obtain ⟨-, localPort, remotePort, network⟩ := ends
  obtain ⟨flip, -, pc, pseudo, bound⟩ := pseudo_const_flip_net net b.incarnation.ends.network network
  obtain ⟨⟨pc', pseudo', base⟩, -⟩ := tx
  have same : pc' = pc := Library.ok_inj (pseudo'.symm.trans (flip.trans pseudo))
  subst same
  have hmx : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) ≤ 65535 := by
    cases net <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
  obtain ⟨w0', h0, v0, -⟩ := be32_mod bytes 0#usize 0 rfl (by omega)
  obtain ⟨w1', h1, -, m1⟩ := be32_mod bytes 4#usize 4 rfl (by omega)
  obtain ⟨w2', h2, -, m2⟩ := be32_mod bytes 8#usize 8 rfl (by omega)
  obtain ⟨w3', h3, -, m3⟩ := be32_mod bytes 12#usize 12 rfl (by omega)
  obtain ⟨w4', h4, -, m4⟩ := be32_mod bytes 16#usize 16 rfl (by omega)
  obtain rfl := Library.ok_inj (h0.symm.trans words.w0_ok)
  obtain rfl := Library.ok_inj (h1.symm.trans words.seq_ok)
  obtain rfl := Library.ok_inj (h2.symm.trans words.ack_ok)
  obtain rfl := Library.ok_inj (h3.symm.trans words.w3_ok)
  obtain rfl := Library.ok_inj (h4.symm.trans words.w4_ok)
  have shifted : i1.val = w0'.val >>> (16#i32 : I32).toNat := by
    obtain ⟨q, run, value, -⟩ := ok_of_spec
      (UScalar.ShiftRight_IScalar_spec w0' 16#i32 (by decide) (by decide))
    rw [← Library.ok_inj (run.symm.trans words.i1_ok)]
    exact value
  have baseVal : b.incarnation.tx_base_sum.val =
      pc'.val + (UScalar.cast .U16 (w0' &&& 65535#u32)).val + (UScalar.cast .U16 i1).val := by
    rw [words.destination, words.source, ← localPort, ← remotePort]; exact base
  obtain ⟨i20, i22, i24, i26, i28, total, sum, a20, a22, a24, a26, a28, aTotal, sumRun, holds⟩ :=
    predicted_hdr_total_spec net bytes pc' b.incarnation.tx_base_sum w0' i1 w1' w2' w3' w4' 0#u64 20#usize
      header (by omega) pseudo bound baseVal v0 shifted m1 m2 m3 m4
      (by decide) (by simp [Wire.words16]) (by change 20 ≤ bytes.length; omega) (Or.inl rfl)
  have whole := CodecMeaning.holds_foldl (bytes.val.drop 20) sum _ holds
  rw [List.append_assoc, show (20#usize : Usize).val = 20 from rfl, List.take_append_drop] at whole
  obtain ⟨v, value, -⟩ := ok_of_spec (CodecMeaning.value_spec ((bytes.val.drop 20).foldl CodecMeaning.ibyte sum))
  obtain rfl := (holds_value_iff_checksumOk net bytes header long _ v whole value).mpr good
  exact ⟨i20, i22, i24, i26, i28, total, sum, a20, a22, a24, a26, a28, aTotal, sumRun, value⟩

end TcpLayerSegmentRead
