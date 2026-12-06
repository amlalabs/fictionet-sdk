import FictionetProtoUdp
import CodecMeaning.Checksum
import Library
import ProtoUdp.Effect.QuadBe
import ProtoUdp.Effect.Quads16Be
import ProtoUdp.Effect.PseudoSum
import UdpRfc

/-! # Pure byte, checksum, and pseudo-header helpers for `UdpDatagram`

Shared byte-packing, word-sum, and pseudo-header lemmas used by `UdpDatagram`. -/

open Aeneas Aeneas.Std Result fictionet_proto_udp

namespace UdpDatagram

set_option quotPrecheck false in
/-- The spec's octets for translated octets: the same bits. -/
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

/-- Named decomposition of a byte list of length at least 8. -/
structure FirstEight where
  b0 : U8
  b1 : U8
  b2 : U8
  b3 : U8
  b4 : U8
  b5 : U8
  b6 : U8
  b7 : U8
  rest : List U8

def firstEight (l : List U8) (h : 8 ≤ l.length) :
    { fe : FirstEight //
      l = fe.b0 :: fe.b1 :: fe.b2 :: fe.b3 :: fe.b4 :: fe.b5 :: fe.b6 :: fe.b7 :: fe.rest } :=
  match l, h with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, _ =>
    ⟨{ b0, b1, b2, b3, b4, b5, b6, b7, rest }, rfl⟩

/-! ## Octets -/

theorem toWire_octs : ∀ l : List U8, Udp.toWire (octs l) = l
  | [] => rfl
  | b :: l => by
    show (⟨(⟨b.bv⟩ : UInt8).toBitVec⟩ : U8) :: Udp.toWire (octs l) = b :: l
    rw [toWire_octs l]

theorem toWire_append (a b : Udp.Bytes) : Udp.toWire (a ++ b) = Udp.toWire a ++ Udp.toWire b :=
  List.map_append ..

/-- The spec's verdict on octets whose header read is refused: no header is
present with a consistent Length. -/
theorem no_header_of_error (b : Udp.Bytes) (e : Udp.RecvError) (he : Udp.decodeHeader b = .error e) :
    ¬ ∃ h, Udp.parseHeader b = some h ∧ Udp.LengthOk b h := by
  rintro ⟨h, hp, hl8, -⟩
  have := (Udp.decodeHeader_ok b h).2 ⟨hp, hl8⟩
  rw [he] at this
  cases this

theorem slice_zero (l : List U8) (n : Nat) : l.slice 0 n = l.take n := by
  simp [List.slice]

theorem slice_eq (l : List U8) (a n : Nat) : l.slice a n = (l.take n).drop a := by
  simp [List.slice, List.drop_take]

/-- The spec's pseudo-header, in translated octets. -/
def pseudoBytes : datagram.Addresses → Nat → List U8
  | .V4 s d, len => s.val ++ d.val ++ [0#u8, 17#u8] ++ Wire.beBytes 2 len
  | .V6 s d, len => s.val ++ d.val ++ Wire.beBytes 4 len ++ [0#u8, 0#u8, 0#u8, 17#u8]

theorem pseudoBytes_even (a : datagram.Addresses) (len : Nat) :
    (pseudoBytes a len).length % 2 = 0 := by
  cases a <;> simp [pseudoBytes, Wire.beBytes]

theorem not_val (x : Std.U16) : (~~~x).val = 65535 - x.val := by
  show (~~~x.bv).toNat = _
  rw [BitVec.toNat_not]; rfl

theorem onesSum_le (l : List U8) : Wire.onesSum l ≤ 65535 := by
  have := Wire.foldCarries_lt (Wire.words16 l).sum
  unfold Wire.onesSum
  omega

/-- `~~~internet` of octets is their one's complement sum. -/
theorem sum_spec (bytes : Slice U8) :
    (do let v ← fictionet_codec.checksum.internet bytes; ok (~~~v)) ⦃ v =>
      v.val = Wire.onesSum bytes.val ⦄ := by
  obtain ⟨v, hv, hc⟩ := Library.ok_of_spec (CodecMeaning.internet_spec bytes)
  rw [hv, bind_ok, WP.spec_ok, not_val, hc, Wire.internetChecksum]
  have := onesSum_le bytes.val
  omega

/-- The digits of a length cut to 32 bits are its digits. -/
theorem beBytes_four_mod (n : Nat) : Wire.beBytes 4 (n % 4294967296) = Wire.beBytes 4 n := by
  have := Wire.beBytes_beNat.beBytes_mod 4 n
  simpa using this

/-- `~~~internet` of a slice holding `L` is the one's complement sum of `L`. -/
theorem sum_of (s : Slice U8) (L : List U8) (h : s.val = L) :
    (do let v ← fictionet_codec.checksum.internet s; ok (~~~v)) ⦃ v =>
      v.val = Wire.onesSum L ⦄ := by
  subst h
  exact sum_spec s

/-- The four octets of a length cut to 32 bits, most significant first. -/
theorem len_bytes (n : Usize) :
    List.map (@UScalar.mk UScalarTy.U8) (UScalar.cast .U32 n).bv.toBEBytes =
      Wire.beBytes 4 n.val := by
  have hb := CodecMeaning.u32_to_be_bytes (UScalar.cast .U32 n)
  have hs := core.num.U32.to_be_bytes.step_spec (UScalar.cast .U32 n)
  simp only [lift, WP.spec_ok] at hs
  rw [← hs, hb, UScalar.cast_val_eq]
  exact beBytes_four_mod n.val

theorem four_cons (l : List U8) (h : l.length = 4) (t : List U8) :
    l[0]'(by omega) :: l[1]'(by omega) :: l[2]'(by omega) :: l[3]'(by omega) :: t = l ++ t := by
  match l, h with
  | [_, _, _, _], _ => rfl

theorem six_cons (l : List U8) (h : 6 ≤ l.length) (t : List U8) :
    l[0]'(by omega) :: l[1]'(by omega) :: l[2]'(by omega) :: l[3]'(by omega) ::
      l[4]'(by omega) :: l[5]'(by omega) :: t = l.take 6 ++ t := by
  match l, h with
  | _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl

theorem sixteen_cons (l : List U8) (h : l.length = 16) (t : List U8) :
    l[0]'(by omega) :: l[1]'(by omega) :: l[2]'(by omega) :: l[3]'(by omega) ::
      l[4]'(by omega) :: l[5]'(by omega) :: l[6]'(by omega) :: l[7]'(by omega) ::
      l[8]'(by omega) :: l[9]'(by omega) :: l[10]'(by omega) :: l[11]'(by omega) ::
      l[12]'(by omega) :: l[13]'(by omega) :: l[14]'(by omega) :: l[15]'(by omega) :: t =
      l ++ t := by
  match l, h with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

/-- The octets `quad_be` sums: equal modulo 65535 to the sum of their two 16-bit
words. -/
theorem quad_be_spec (b : Std.Array U8 4#usize) :
    datagram.quad_be b ⦃ v =>
      v.val % 65535 = (Wire.words16 b.val).sum % 65535 ∧ v.val < 4294967296 ⦄ := by
  rw [ProtoUdpEffect.quad_be_eq, WP.spec_ok]
  unfold ProtoUdpEffect.quadBeValue
  have h0 : b.val.length = 4 := by simp
  match hb : b.val, h0 with
  | [b0, b1, b2, b3], _ =>
    have hb0 : b0.val < 256 := by scalar_tac
    have hb1 : b1.val < 256 := by scalar_tac
    have hb2 : b2.val < 256 := by scalar_tac
    have hb3 : b3.val < 256 := by scalar_tac
    have hu : (core.num.U32.from_be_bytes b).val = Wire.beNat b.val :=
      CodecMeaning.u32_from_be_bytes b
    have hcast : (UScalar.cast UScalarTy.U64 (core.num.U32.from_be_bytes b)).val =
        (core.num.U32.from_be_bytes b).val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    rw [hcast, hu, hb]
    simp only [Wire.beNat, Wire.words16, List.foldl_cons, List.foldl_nil, List.sum_cons,
      List.sum_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    omega

/-- Sixteen octets summed as four 32-bit big-endian words: equal modulo 65535 to
the sum of their eight 16-bit words. -/
theorem quads16_be_spec (b : Std.Array U8 16#usize) :
    datagram.quads16_be b ⦃ v =>
      v.val % 65535 = (Wire.words16 b.val).sum % 65535 ∧ v.val < 17179869184 ⦄ := by
  rw [ProtoUdpEffect.quads16_be_eq, WP.spec_ok, ProtoUdpEffect.quads16BeValue_val]
  have h0 : b.val.length = 16 := by simp
  match hb : b.val, h0 with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
    have hq0 := quad_be_spec (ProtoUdpEffect.quadSlice b 0)
    have hq1 := quad_be_spec (ProtoUdpEffect.quadSlice b 4)
    have hq2 := quad_be_spec (ProtoUdpEffect.quadSlice b 8)
    have hq3 := quad_be_spec (ProtoUdpEffect.quadSlice b 12)
    rw [ProtoUdpEffect.quad_be_eq, WP.spec_ok] at hq0 hq1 hq2 hq3
    have hq0m := hq0.1; have hq0b := hq0.2
    have hq1m := hq1.1; have hq1b := hq1.2
    have hq2m := hq2.1; have hq2b := hq2.2
    have hq3m := hq3.1; have hq3b := hq3.2
    simp only [ProtoUdpEffect.quadSlice, hb, Std.Array.make, Std.Array.from_val,
      List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Wire.words16, List.sum_cons, List.sum_nil, Nat.add_zero]
      at hq0m hq1m hq2m hq3m hq0b hq1b hq2b hq3b ⊢
    omega

theorem words16_be2 (n : Nat) :
    (Wire.words16 (Wire.beBytes 2 n)).sum = n % 65536 := by
  simp only [Wire.beBytes, Wire.words16, List.sum_cons, List.sum_nil, Nat.add_zero,
    Nat.reducePow, Nat.div_one, Wire.byte_val]
  omega

theorem words16_be4 (n : Nat) :
    (Wire.words16 (Wire.beBytes 4 n)).sum % 65535 = (n % 4294967296) % 65535 := by
  simp only [Wire.beBytes, Wire.words16, List.sum_cons, List.sum_nil, Nat.add_zero,
    Nat.reducePow, Nat.div_one, Wire.byte_val]
  have h1 : n / 4294967296 = n / 16777216 / 256 := by rw [Nat.div_div_eq_div_mul]
  have h2 : n / 16777216 = n / 65536 / 256 := by rw [Nat.div_div_eq_div_mul]
  have h3 : n / 65536 = n / 256 / 256 := by rw [Nat.div_div_eq_div_mul]
  omega

/-- Named properties of the running pseudo-header word sum. -/
structure PseudoSumFact (a : datagram.Addresses) (len : Usize) (v : U64) : Prop where
  mod_eq : v.val % 65535 = (Wire.words16 (pseudoBytes a len.val)).sum % 65535
  pos : 0 < v.val
  words_pos : 0 < (Wire.words16 (pseudoBytes a len.val)).sum
  bound : v.val < 40000000000

/-- What `pseudo_sum` gives: a positive number equal modulo 65535 to the sum of
the pseudo-header's 16-bit words. -/
theorem pseudo_sum_spec (a : datagram.Addresses) (len : Usize) :
    datagram.pseudo_sum a len ⦃ v => PseudoSumFact a len v ⦄ := by
  have hp : (UScalar.cast UScalarTy.U64 datagram.PROTOCOL).val = 17 := by
    rw [ProtoUdpEffect.protocol_eq]; decide
  cases a with
  | V4 source destination =>
    have hq0 := quad_be_spec source
    have hq1 := quad_be_spec destination
    rw [ProtoUdpEffect.quad_be_eq, WP.spec_ok] at hq0 hq1
    have hq0m := hq0.1; have hq0b := hq0.2
    have hq1m := hq1.1; have hq1b := hq1.2
    obtain ⟨s1, hs1ok, hs1⟩ := Library.ok_of_spec
      (U64.add_spec (x := ProtoUdpEffect.quadBeValue source)
        (y := ProtoUdpEffect.quadBeValue destination) (by scalar_tac))
    obtain ⟨s2, hs2ok, hs2⟩ := Library.ok_of_spec
      (U64.add_spec (x := s1) (y := UScalar.cast .U64 datagram.PROTOCOL) (by scalar_tac))
    have hl : (UScalar.cast UScalarTy.U64 (UScalar.cast UScalarTy.U16 len)).val =
        len.val % 65536 := by
      rw [UScalar.cast_val_eq, UScalar.cast_val_eq]; norm_num; omega
    obtain ⟨s3, hs3ok, hs3⟩ := Library.ok_of_spec
      (U64.add_spec (x := s2) (y := UScalar.cast .U64 (UScalar.cast .U16 len)) (by scalar_tac))
    rw [ProtoUdpEffect.pseudo_sum_of_run (.v4 (.mk hs1ok hs2ok hs3ok)), WP.spec_ok]
    have hw : (Wire.words16 (pseudoBytes (.V4 source destination) len.val)).sum =
        (Wire.words16 source.val).sum + (Wire.words16 destination.val).sum +
        17 + len.val % 65536 := by
      simp only [pseudoBytes]
      rw [Wire.words16_sum_append _ _ (by simp), Wire.words16_sum_append _ _ (by simp),
        Wire.words16_sum_append _ _ (by simp), words16_be2]
      simp [Wire.words16]
    exact {
      mod_eq := by rw [hw]; omega
      pos := by omega
      words_pos := by rw [hw]; omega
      bound := by omega
    }
  | V6 source destination =>
    have hq0 := quads16_be_spec source
    have hq1 := quads16_be_spec destination
    rw [ProtoUdpEffect.quads16_be_eq, WP.spec_ok] at hq0 hq1
    have hq0m := hq0.1; have hq0b := hq0.2
    have hq1m := hq1.1; have hq1b := hq1.2
    obtain ⟨s1, hs1ok, hs1⟩ := Library.ok_of_spec
      (U64.add_spec (x := ProtoUdpEffect.quads16BeValue source)
        (y := ProtoUdpEffect.quads16BeValue destination) (by scalar_tac))
    obtain ⟨s2, hs2ok, hs2⟩ := Library.ok_of_spec
      (U64.add_spec (x := s1) (y := UScalar.cast .U64 datagram.PROTOCOL) (by scalar_tac))
    have hl : (UScalar.cast UScalarTy.U64 (UScalar.cast UScalarTy.U32 len)).val =
        len.val % 4294967296 := by
      rw [UScalar.cast_val_eq, UScalar.cast_val_eq]; norm_num; omega
    obtain ⟨s3, hs3ok, hs3⟩ := Library.ok_of_spec
      (U64.add_spec (x := s2) (y := UScalar.cast .U64 (UScalar.cast .U32 len)) (by scalar_tac))
    rw [ProtoUdpEffect.pseudo_sum_of_run (.v6 (.mk hs1ok hs2ok hs3ok)), WP.spec_ok]
    have hw : (Wire.words16 (pseudoBytes (.V6 source destination) len.val)).sum =
        (Wire.words16 source.val).sum + (Wire.words16 destination.val).sum +
        (Wire.words16 (Wire.beBytes 4 len.val)).sum + 17 := by
      simp only [pseudoBytes]
      rw [Wire.words16_sum_append _ _ (by simp [Wire.beBytes]),
        Wire.words16_sum_append _ _ (by simp), Wire.words16_sum_append _ _ (by simp)]
      simp [Wire.words16]
    have h4 := words16_be4 len.val
    exact {
      mod_eq := by rw [hw]; omega
      pos := by omega
      words_pos := by rw [hw]; omega
      bound := by omega
    }

/-- The spec's zeroed datagram is the first six octets, a zero field and the
octets after the header. -/
theorem zeroField_octs (l : List U8) :
    Udp.toWire (Udp.zeroChecksumField (octs l)) = l.take 6 ++ [0#u8, 0#u8] ++ l.drop 8 := by
  simp only [Udp.zeroChecksumField, toWire_append, ← List.map_take, ← List.map_drop, toWire_octs]
  rfl

theorem slice_idx_eq (o : Slice U8) (k : Usize) (b : U8)
    (hk : k.val < o.length) (heq : o.val[k.val]'hk = b) :
    Slice.index_usize o k = ok b := by
  obtain ⟨x, hxok, hx⟩ := Library.ok_of_spec
    (by step as ⟨x, hx⟩; exact hx : Slice.index_usize o k ⦃ x => x = o.val[k.val]'hk ⦄)
  rw [hx, heq] at hxok
  exact hxok

/-- The header read from the first Length octets is the header of the
octets IP delivered. -/
theorem parseHeader_take (b : Udp.Bytes) (n : Nat) (hn : 8 ≤ n) :
    Udp.parseHeader (b.take n) = Udp.parseHeader b := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
  match b with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] => rfl

theorem be2 (x : Std.U16) :
    List.map (@UScalar.mk UScalarTy.U8) x.bv.toBEBytes = Wire.beBytes 2 x.val := by
  have hs := core.num.U16.to_be_bytes.step_spec x
  simp only [lift, WP.spec_ok] at hs
  rw [← hs, UdpHeader.to_be_bytes_val]

theorem u64_to_be_bytes (x : U64) :
    (core.num.U64.to_be_bytes x).val = Wire.beBytes 8 x.val := by
  have number : Wire.beNat (core.num.U64.to_be_bytes x).val = x.val := by
    have digits := core.num.U64.to_be_bytes.step_spec x
    simp only [lift, WP.spec_ok] at digits
    have mapped : (x.bv.toBEBytes.map (@UScalar.mk .U8)).map U8.bv = x.bv.toBEBytes := by
      rw [List.map_map]
      exact List.map_id _
    rw [digits, ← CodecMeaning.fromBEBytes_toNat, mapped]
    rw [BitVec.fromBEBytes, BitVec.toNat_cast, BitVec.toBEBytes, List.reverse_reverse]
    rw [BitVec.fromLEBytes_toLEBytes (w := 64) (by decide)]
    rfl
  have bytes := Wire.beBytes_beNat (core.num.U64.to_be_bytes x).val
  have size : (core.num.U64.to_be_bytes x).val.length = 8 := by simp
  rw [size, number] at bytes
  exact bytes.symm

theorem be_split : ∀ (a b x y : Nat), y < 256 ^ b →
    Wire.beBytes (a + b) (x * 256 ^ b + y) = Wire.beBytes a x ++ Wire.beBytes b y
  | 0, b, x, y, hy => by
    rw [Nat.zero_add, show Wire.beBytes 0 x = [] from rfl, List.nil_append,
      ← Wire.beBytes_beNat.beBytes_mod b (x * 256 ^ b + y), ← Wire.beBytes_beNat.beBytes_mod b y,
      Nat.add_comm, Nat.add_mul_mod_self_right]
  | a + 1, b, x, y, hy => by
    have hp : 0 < 256 ^ b := pow_pos (by norm_num) _
    have hd : (x * 256 ^ b + y) / 256 ^ b = x := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hy, Nat.zero_add]
    have e1 : Wire.beBytes (a + 1 + b) (x * 256 ^ b + y) =
        Wire.byte ((x * 256 ^ b + y) / 256 ^ (a + b)) :: Wire.beBytes (a + b) (x * 256 ^ b + y) := by
      rw [show a + 1 + b = (a + b) + 1 by omega]; rfl
    rw [e1, be_split a b x y hy]
    show _ = (Wire.byte (x / 256 ^ a) :: Wire.beBytes a x) ++ Wire.beBytes b y
    rw [pow_add, Nat.mul_comm (256 ^ a), ← Nat.div_div_eq_div_mul, hd]
    rfl

theorem setSlice_head (l t : List U8) (h : t.length = 8) (hl : 8 ≤ l.length) :
    l.setSlice! 0 t = t ++ l.drop 8 := by
  simp only [List.setSlice!, List.take_zero, List.nil_append, Nat.sub_zero, h, Nat.zero_add]
  rw [Nat.min_eq_left hl, List.take_of_length_le (by omega)]

theorem octs_be2 (n : Nat) : octs (Wire.beBytes 2 n) = Udp.beBytes 2 n := by
  have hb : ∀ k, (⟨(Wire.byte k).bv⟩ : UInt8) = UInt8.ofNat k := by
    intro k
    apply UInt8.toNat.inj
    show (Wire.byte k).val = (BitVec.ofNat 8 k).toNat
    rw [Wire.byte_val, BitVec.toNat_ofNat]
  simp only [Wire.beBytes, Udp.beBytes, List.map_cons, List.map_nil, hb]

end UdpDatagram
