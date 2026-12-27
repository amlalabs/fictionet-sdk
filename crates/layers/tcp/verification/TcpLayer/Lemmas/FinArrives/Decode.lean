import TcpLayer.Lemmas.SegmentRead.Words
import TcpLayer.Lemmas.GeneralTake.Decode

/-! # The words and the decode of a segment with FIN and ACK and a 20-octet header

`fin_words`: the header words `take` reads from a segment of at least 20 octets, and its
octet 13 (the flags). `fin_decoded`: on a 20-octet segment the RFC decoder accepts with FIN
and ACK among the flags (PSH aside, no other), `decode_received` answers `Ok` and `seg_of`
reads the ports, SEQ, ACK, window and flags of the octets, a 20-octet header, no text, no
timestamps and no SACK blocks. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopDataTakePredictedDecode (shr_val)
open TcpLayerTopHandshakeDiscardedHelpers
open TcpLayerSegmentRead

set_option autoImplicit false

namespace TcpLayerFinArrives

/-- Octet 13 with FIN and ACK alone, PSH aside, is 17 (25 with PSH). -/
theorem fin_octet {n : Nat} {psh : Bool} (small : n < 256)
    (flags : TcpProtoSpec.Flags.ofNat n =
      { cwr := false, ece := false, urg := false, ack := true, psh := psh, rst := false, syn := false,
        fin := true }) : n = 17 ∨ n = 25 := by
  simp only [TcpProtoSpec.Flags.ofNat, TcpProtoSpec.Flags.mk.injEq, Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq, decide_eq_false_iff_not] at flags
  omega

/-- The header words `take` reads from a segment of at least 20 octets, and octet 13, which
is the flags field `take` reads from the fourth word. -/
theorem fin_words (bytes : Slice U8) (long : 20 ≤ bytes.length) :
    ∃ (w0 seqWire ackWire w3 w4 i1 i3 i4 : U32) (hl : Usize) (f : U8),
      be32 bytes 0#usize = ok w0 ∧ be32 bytes 4#usize = ok seqWire ∧
      be32 bytes 8#usize = ok ackWire ∧ be32 bytes 12#usize = ok w3 ∧ be32 bytes 16#usize = ok w4 ∧
      w0 >>> 16#i32 = ok i1 ∧ w3 >>> 28#i32 = ok i3 ∧ w3 >>> 16#i32 = ok i4 ∧
      UScalar.cast .Usize i3 * 4#usize = ok hl ∧
      Slice.index_usize bytes 13#usize = ok f ∧ UScalar.cast .U8 (i4 &&& 255#u32) = f := by
  obtain ⟨w0, h0, -, -⟩ := be32_mod bytes 0#usize 0 rfl (by omega)
  obtain ⟨w1, h1, -, -⟩ := be32_mod bytes 4#usize 4 rfl (by omega)
  obtain ⟨w2, h2, -, -⟩ := be32_mod bytes 8#usize 8 rfl (by omega)
  obtain ⟨w3, h3, v3, -⟩ := be32_mod bytes 12#usize 12 rfl (by omega)
  obtain ⟨w4, h4, -, -⟩ := be32_mod bytes 16#usize 16 rfl (by omega)
  simp only [Nat.reduceAdd] at v3
  obtain ⟨i1, r1⟩ := shift_ok w0 16#i32 (by decide) (by decide)
  obtain ⟨i3, r3⟩ := shift_ok w3 28#i32 (by decide) (by decide)
  obtain ⟨i4, r4⟩ := shift_ok w3 16#i32 (by decide) (by decide)
  have e3 : i3.val = w3.val / 2 ^ 28 := shr_val w3 i3 28 (by decide) 28#i32 (by decide) (by decide) (by decide) r3
  have e4 : i4.val = w3.val / 2 ^ 16 := shr_val w3 i4 16 (by decide) 16#i32 (by decide) (by decide) (by decide) r4
  have p16 : (2 : Nat) ^ 16 = 65536 := by norm_num
  have p28 : (2 : Nat) ^ 28 = 268435456 := by norm_num
  rw [p16] at e4
  rw [p28] at e3
  have w3lt : w3.val < 4294967296 := w3.hBounds
  have i3lt : i3.val < 16 := by omega
  have castVal : (UScalar.cast .Usize i3).val = i3.val := by scalar_tac
  obtain ⟨hl, mul, -⟩ := ok_of_spec (UScalar.mul_spec (x := UScalar.cast .Usize i3) (y := 4#usize)
    (by rw [castVal]; scalar_tac))
  have inside : 13 < bytes.val.length := by have : bytes.val.length = bytes.length := rfl; omega
  obtain ⟨f, run, fv⟩ := ok_of_spec (Slice.index_usize_spec bytes 13#usize (by simpa using inside))
  refine ⟨w0, w1, w2, w3, w4, i1, i3, i4, hl, f, h0, h1, h2, h3, h4, r1, r3, r4, mul, run, ?_⟩
  have fe : f = bytes.val[13]! := by
    rw [fv]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem inside]
  have small : ∀ k : Nat, (bytes.val[k]! : U8).val < 256 := fun k => (bytes.val[k]! : U8).bv.isLt
  have s12 := small 12; have s13 := small 13; have s14 := small 14; have s15 := small 15
  apply UScalar.eq_of_val_eq
  rw [fe, UScalar.cast_val_eq, UScalar.val_and]
  change (i4.val &&& (2 ^ 8 - 1)) % 2 ^ 8 = _
  rw [Nat.and_two_pow_sub_one_eq_mod, e4, v3]
  omega

/-- On a 20-octet segment the RFC decoder accepts, from the connection's peer, with FIN and
ACK among the flags (PSH aside, no other), at RCV.NXT and acknowledging SND.UNA: the general
path's decoder answers `Ok`, and the segment it reads has the octets' ports, SEQ, ACK and
window, the flags 17 (FIN, ACK) or 25 (FIN, PSH, ACK) as the PSH bit of octet 13 says, a
20-octet header, no text, no timestamps and no SACK blocks. -/
theorem fin_decoded {Bf Rn : Type} {b : conn.Conn Bf Rn} {net : fictionet_proto_tcp.segment.Network}
    {sp dp window : U16} {bytes : Slice U8}
    (segment : ∃ (segment : TcpProtoSpec.Segment) (psh : Bool) (ackWire : U32) (seqWire : U32),
      TcpProtoSpec.decode (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = .ok segment ∧
      segment.header.srcPort.toNat = sp.val ∧ segment.header.dstPort.toNat = dp.val ∧
      segment.header.flags = { cwr := false, ece := false, urg := false, ack := true, psh := psh,
                               rst := false, syn := false, fin := true } ∧
      segment.options = [] ∧ segment.data = [] ∧
      segment.header.window.toNat = window.val ∧
      segment.header.seq.toNat = seqWire.val ∧ seq.wire b.recv.next = ok seqWire ∧
      segment.header.ack.toNat = ackWire.val ∧ seq.wire b.send.una = ok ackWire)
    (size : bytes.length = 20) :
    ∃ (d : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg),
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d) ∧
      arrive.seg_of d (Slice.len bytes) = ok sg ∧
      d.fields.source_port = sp ∧ d.fields.destination_port = dp ∧
      seq.wire b.recv.next = ok sg.seq ∧ seq.wire b.send.una = ok sg.ack ∧
      (sg.flags = 17#u8 ∨ sg.flags = 25#u8) ∧ sg.window = window ∧
      sg.at = 20#usize ∧ sg.text = 0#usize ∧ sg.stamps = none ∧
      d.options.timestamps = none ∧ d.options.sack_len = 0#u8 := by
  obtain ⟨seg, psh, ackWire, seqWire, dec, src, dst, flg, -, -, win, sq, atSeq, ak, atAck⟩ := segment
  obtain ⟨head, -, low, high, -, -⟩ := decoded_parts dec
  have len : bytes.val.length = 20 := size
  rw [TcpSegmentRfc.tb_length] at high
  rw [head] at src dst flg win sq ak
  simp only [TcpProtoSpec.parseHeader, UInt16.toNat_ofNat', UInt32.toNat_ofNat'] at src dst flg win sq ak low high
  rw [TcpSegmentRfc.be16At_tb _ _ (by omega)] at src dst win
  rw [TcpSegmentRfc.be32At_tb _ _ (by omega)] at sq ak
  rw [TcpSegmentRfc.byteAt_tb _ _ (by omega)] at low high flg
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
  have five : bytes.val[12]!.val / 16 = 5 := by omega
  have off : UScalar.cast .Usize i3 = 5#usize := by
    apply UScalar.eq_of_val_eq
    have i3v : i3.val = 5 := by omega
    rw [UScalar.cast_val_eq, i3v]
    rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
  have hhl : UScalar.cast .Usize i3 * 4#usize = ok 20#usize := by rw [off]; exact five_words
  obtain ⟨d, hdec, -, -⟩ := TcpLayerGeneralTake.decode_received_accepts net bytes dec
  obtain ⟨hsp, hdp, sg, text, hsg, htext, sgEq⟩ := TcpLayerTopDataTakePredictedDecode.predicted_seg net
    bytes d hdec w0 w1 w2 w3 i1 i3 i4 20#usize h0 h1 h2 h3 r1 r3 r4 hhl
  obtain ⟨tsNone, sack0⟩ := TcpLayerTopDataTakePredictedDecode.predicted_options_none net bytes d hdec five
  have le20 : (20#usize : Usize) ≤ Slice.len bytes := by
    show 20 ≤ (Slice.len bytes).val
    rw [Slice.len_val]; omega
  obtain ⟨t, tRun, tVal, -⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len bytes) (y := 20#usize) le20)
  rw [htext] at tRun
  obtain rfl := Library.ok_inj tRun
  have text0 : text = 0#usize := UScalar.eq_of_val_eq (by rw [tVal, Slice.len_val]; show bytes.length - 20 = 0; omega)
  have flagVal : (UScalar.cast .U8 (i4 &&& 255#u32)).val = bytes.val[13]!.val := by
    rw [UScalar.cast_val_eq, UScalar.val_and]
    change (i4.val &&& (2 ^ 8 - 1)) % 2 ^ 8 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, e4, v3]
    omega
  have octet := fin_octet s13 flg
  subst sgEq
  refine ⟨d, _, hdec, hsg, ?_, ?_, atSeq, atAck, ?_, ?_, rfl, text0, by simp only [tsNone], tsNone, sack0⟩
  · rw [hsp]
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, e1, v0]
    simp only [UScalarTy.numBits]
    rw [p16]; omega
  · rw [hdp]
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, UScalar.val_and]
    change (w0.val &&& (2 ^ 16 - 1)) % 2 ^ 16 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, v0, p16]; omega
  · rcases octet with e | e
    · exact Or.inl (UScalar.eq_of_val_eq (flagVal.trans e))
    · exact Or.inr (UScalar.eq_of_val_eq (flagVal.trans e))
  · apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, UScalar.val_and]
    change (w3.val &&& (2 ^ 16 - 1)) % 2 ^ 16 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, v3, p16]; omega

end TcpLayerFinArrives
