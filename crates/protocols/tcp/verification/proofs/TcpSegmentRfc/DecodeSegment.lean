import TcpSegmentRfc.DecodeOptions
import TcpSegmentRfc.Constants

open Aeneas Aeneas.Std Result
open fictionet_proto_tcp fictionet_codec CodecMeaning

set_option autoImplicit false

namespace TcpSegmentRfc

/-! ## The checksum -/

theorem words16_tb : ∀ l : List U8, TcpProtoSpec.words16 (tb l) = Wire.words16 l
  | [] => rfl
  | [a] => by simp [tb, TcpProtoSpec.words16, Wire.words16]
  | a :: b :: l => by
    simp only [tb, List.map_cons, TcpProtoSpec.words16, Wire.words16]
    rw [← words16_tb l]
    simp [tb]

theorem words16_lt : ∀ l : List U8, ∀ w ∈ Wire.words16 l, w < 65536
  | [] => by simp [Wire.words16]
  | [a] => by have := u8_lt a; simp [Wire.words16]; omega
  | a :: b :: l => by
    have := u8_lt a
    have := u8_lt b
    intro w hw
    simp only [Wire.words16, List.mem_cons] at hw
    rcases hw with hw | hw
    · omega
    · exact words16_lt l w hw

/-- The spec's end-around-carry sum is the sum with its carries folded. -/
theorem foldl_onesAdd (ws : List Nat) (hw : ∀ w ∈ ws, w < 65536) :
    ∀ acc, acc < 65536 → ws.foldl TcpProtoSpec.onesAdd acc = Wire.foldCarries (acc + ws.sum) := by
  induction ws with
  | nil => intro acc h; simp [Wire.foldCarries_of_lt h]
  | cons w ws ih =>
    intro acc h
    have hw0 := hw w (List.mem_cons_self ..)
    have hstep : TcpProtoSpec.onesAdd acc w = Wire.foldCarries (acc + w) := by
      unfold TcpProtoSpec.onesAdd
      simp only
      rw [Wire.foldCarries_eq]
      split <;> split <;> omega
    rw [List.foldl_cons, hstep, ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) _ (Wire.foldCarries_lt _),
      Wire.foldCarries_add_left, List.sum_cons, Nat.add_assoc]

theorem onesSum_tb (l : List U8) :
    TcpProtoSpec.onesSum (TcpProtoSpec.words16 (tb l)) = Wire.onesSum l := by
  rw [TcpProtoSpec.onesSum, words16_tb, foldl_onesAdd _ (words16_lt l) 0 (by omega), Nat.zero_add]
  rfl

theorem beBytes_tb : ∀ w n, tb (Wire.beBytes w n) = TcpProtoSpec.beBytes w n
  | 0, n => rfl
  | w + 1, n => by
    rw [Wire.beBytes, tb_cons, beBytes_tb w n]
    unfold TcpProtoSpec.beBytes
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · apply UInt8.toNat.inj
      simp [Wire.byte_val]
    · apply List.map_congr_left
      intro i hi
      simp only [Function.comp, List.mem_range] at hi ⊢
      congr 3
      omega

/-- The network of the translation as the spec's. -/
def netOf : segment.Network → TcpProtoSpec.Network
  | .V4 s d => .ipv4 s.bv d.bv
  | .V6 s d => .ipv6 s.bv d.bv

/-- The pseudo-header octets the translation sums. -/
def pseudoBytes : segment.Network → Nat → List U8
  | .V4 s d, len => Wire.beBytes 4 s.val ++ Wire.beBytes 4 d.val ++ [0#u8, 6#u8] ++ Wire.beBytes 2 len
  | .V6 s d, len => Wire.beBytes 16 s.val ++ Wire.beBytes 16 d.val ++ Wire.beBytes 4 len ++ [0#u8, 0#u8, 0#u8, 6#u8]

theorem pseudoBytes_tb (net : segment.Network) (len : Nat) :
    tb (pseudoBytes net len) = TcpProtoSpec.pseudoHeader (netOf net) len := by
  cases net with
  | V4 s d =>
    simp only [pseudoBytes, netOf, TcpProtoSpec.pseudoHeader, tb, List.map_append, ← beBytes_tb]
    rfl
  | V6 s d =>
    simp only [pseudoBytes, netOf, TcpProtoSpec.pseudoHeader, tb, List.map_append, ← beBytes_tb]
    rfl

theorem pseudoBytes_even (net : segment.Network) (len : Nat) : (pseudoBytes net len).length % 2 = 0 := by
  cases net <;> simp [pseudoBytes, Wire.beBytes]

theorem zeroField_tb (b : List U8) (h : 18 ≤ b.length) :
    TcpProtoSpec.zeroChecksumField (tb b) = tb (b.take 16 ++ [0#u8, 0#u8] ++ b.drop 18) := by
  obtain ⟨A, x, y, C, rfl, hA⟩ : ∃ A x y C, b = A ++ x :: y :: C ∧ A.length = 16 := by
    refine ⟨b.take 16, b[16]!, b[17]!, b.drop 18, ?_, by simp; omega⟩
    rw [← drop_cons_bang _ _ (by omega), ← drop_cons_bang _ _ (by omega), List.take_append_drop]
  unfold TcpProtoSpec.zeroChecksumField
  simp only [tb, List.map_append, List.map_cons]
  rw [List.set_append_right _ _ (by simp [hA]), List.set_append_right _ _ (by simp [hA])]
  simp [hA, List.drop_append]

theorem words16_zero_field (P b : List U8) (hP : P.length % 2 = 0) (h : 18 ≤ b.length) :
    (Wire.words16 (P ++ (b.take 16 ++ [0#u8, 0#u8] ++ b.drop 18))).sum =
      (Wire.words16 (P ++ b.take 16 ++ b.drop 18)).sum := by
  have h16 : (b.take 16).length = 16 := by simp; omega
  rw [Wire.words16_sum_append _ _ hP, Wire.words16_sum_append _ _ (by rw [List.length_append, h16]; rfl),
    Wire.words16_sum_append _ _ (by rw [h16]), List.append_assoc,
    Wire.words16_sum_append _ _ hP, Wire.words16_sum_append _ _ (by rw [h16])]
  simp [Wire.words16]

/-- The words of `2 k` big-endian octets of `n` add up, modulo 65535, to
`n` modulo `65536 ^ k`: each word is a digit base 65536, and 65536 is 1
more than 65535. -/
theorem words16_beBytes_mod : ∀ (k n : Nat),
    (Wire.words16 (Wire.beBytes (2 * k) n)).sum % 65535 = n % 65536 ^ k % 65535
  | 0, n => by simp [Wire.beBytes, Wire.words16, Nat.mod_one]
  | k + 1, n => by
    have ih := words16_beBytes_mod k n
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Wire.beBytes, Wire.beBytes, Wire.words16, List.sum_cons,
      Wire.byte_val, Wire.byte_val]
    have hq : (256 : Nat) ^ (2 * k) = 65536 ^ k := by rw [pow_mul]; norm_num
    have hp : (256 : Nat) ^ (2 * k + 1) = 65536 ^ k * 256 := by rw [pow_succ, hq]
    rw [hp, hq, ← Nat.div_div_eq_div_mul]
    have hP : 65536 ^ k % 65535 = 1 := by rw [Nat.pow_mod]; norm_num
    have hmod : n % 65536 ^ (k + 1) = n % 65536 ^ k + 65536 ^ k * (n / 65536 ^ k % 65536) := by
      rw [pow_succ, Nat.mod_mul]
    rw [hmod]
    generalize n / 65536 ^ k = m
    have hy : (65536 ^ k * (m % 65536)) % 65535 = (m % 65536) % 65535 := by
      rw [Nat.mul_mod, hP, one_mul, Nat.mod_mod]
    generalize 65536 ^ k * (m % 65536) = y at hy ⊢
    generalize (Wire.words16 (Wire.beBytes (2 * k) n)).sum = S at ih ⊢
    generalize n % 65536 ^ k = r at ih ⊢
    omega

/-- The four 32-bit words of a 128-bit number add up, modulo 65535, to the
number, since 2^32 is 1 more than a multiple of 65535. -/
theorem quad_mod (A : Nat) (h : A < 340282366920938463463374607431768211456) :
    (A / 79228162514264337593543950336 % 4294967296 + A / 18446744073709551616 % 4294967296 +
        A / 4294967296 % 4294967296 + A % 4294967296) % 65535 = A % 65535 ∧
      A / 79228162514264337593543950336 % 4294967296 + A / 18446744073709551616 % 4294967296 +
        A / 4294967296 % 4294967296 + A % 4294967296 < 17179869184 := by
  have e1 := Nat.mod_add_div A 4294967296
  have e2 := Nat.mod_add_div (A / 4294967296) 4294967296
  have e3 := Nat.mod_add_div (A / 18446744073709551616) 4294967296
  have d2 : A / 4294967296 / 4294967296 = A / 18446744073709551616 := by rw [Nat.div_div_eq_div_mul]
  have d3 : A / 18446744073709551616 / 4294967296 = A / 79228162514264337593543950336 := by
    rw [Nat.div_div_eq_div_mul]
  have b3 : A / 79228162514264337593543950336 < 4294967296 := Nat.div_lt_of_lt_mul (by omega)
  rw [d2] at e2
  rw [d3] at e3
  have br0 := Nat.mod_lt A (by norm_num : 0 < 4294967296)
  have br1 := Nat.mod_lt (A / 4294967296) (by norm_num : 0 < 4294967296)
  have br2 := Nat.mod_lt (A / 18446744073709551616) (by norm_num : 0 < 4294967296)
  generalize A / 79228162514264337593543950336 = q3 at *
  generalize A / 18446744073709551616 = q2 at *
  generalize A / 4294967296 = q1 at *
  generalize A % 4294967296 = r0 at *
  generalize q1 % 4294967296 = r1 at *
  generalize q2 % 4294967296 = r2 at *
  rw [Nat.mod_eq_of_lt b3]
  have hA : A = (q3 + r2 + r1 + r0) +
      65535 * (65537 * r1 + 281479271743489 * r2 + 1208944266640182156001281 * q3) := by omega
  constructor
  · rw [hA, Nat.add_mul_mod_self_left]
  · omega

/-- The four 32-bit words of an address add up, modulo 65535, to the
address. -/
theorem quads_spec (a : U128) :
    segment.quads a ⦃ v => v.val % 65535 = a.val % 65535 ∧ v.val < 17179869184 ⦄ := by
  unfold segment.quads
  simp only [lift, bind_ok]
  have ha : a.val < 340282366920938463463374607431768211456 := by scalar_tac
  step as ⟨i, hi, _⟩
  step as ⟨i3, hi3, _⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7, _⟩
  step as ⟨i10, hi10⟩
  step as ⟨v, hv⟩
  simp only [UScalar.cast_val_eq, Nat.shiftRight_eq_div_pow] at hi hi3 hi7 hi6 hi10 hv
  have p32 : (2 : Nat) ^ UScalarTy.U32.numBits = 4294967296 := by rfl
  have p64 : (2 : Nat) ^ UScalarTy.U64.numBits = 18446744073709551616 := by rfl
  have m64 : ∀ x : Nat, x % 4294967296 % 18446744073709551616 = x % 4294967296 :=
    fun x => Nat.mod_eq_of_lt (by omega)
  simp only [p32, p64, m64] at hi6 hi10 hv
  have e96 : (2 : Nat) ^ 96 = 79228162514264337593543950336 := by rfl
  have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := by rfl
  have e32 : (2 : Nat) ^ 32 = 4294967296 := by rfl
  rw [e96] at hi
  rw [e64] at hi3
  rw [e32] at hi7
  rw [hi, hi3] at hi6
  rw [hi7, hi6] at hi10
  rw [hi10] at hv
  rw [hv]
  exact quad_mod a.val ha

/-- `pseudo_sum` is the sum of the pseudo-header's words modulo 65535, and
both are at least the protocol number, 6. -/
theorem pseudo_sum_spec (net : segment.Network) (len : Usize) (hl : len.val < 65536) :
    segment.pseudo_sum net len ⦃ v =>
      v.val % 65535 = (Wire.words16 (pseudoBytes net len.val)).sum % 65535 ∧ 6 ≤ v.val ∧
        6 ≤ (Wire.words16 (pseudoBytes net len.val)).sum ∧ v.val < 68719476736 ⦄ := by
  have hlu : (UScalar.cast UScalarTy.U64 len).val = len.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have : (2 : Nat) ^ UScalarTy.U64.numBits = 18446744073709551616 := rfl; omega)
  have hpr : (UScalar.cast UScalarTy.U64 segment.PROTOCOL).val = 6 := by simp [segment.PROTOCOL_eq]
  unfold segment.pseudo_sum segment.pseudo_const
  cases net with
  | V4 s d =>
    have hs : s.val < 4294967296 := by scalar_tac
    have hd : d.val < 4294967296 := by scalar_tac
    have m1 := words16_beBytes_mod 2 s.val
    have m2 := words16_beBytes_mod 2 d.val
    have m3 := words16_beBytes_mod 1 len.val
    simp only [show 2 * 2 = 4 from rfl, show 2 * 1 = 2 from rfl, show (65536 : Nat) ^ 2 = 4294967296 from rfl,
      pow_one] at m1 m2 m3
    have hw : (Wire.words16 (pseudoBytes (.V4 s d) len.val)).sum = (Wire.words16 (Wire.beBytes 4 s.val)).sum +
        (Wire.words16 (Wire.beBytes 4 d.val)).sum + 6 + (Wire.words16 (Wire.beBytes 2 len.val)).sum := by
      simp only [pseudoBytes]
      rw [Wire.words16_sum_append _ _ (by simp [Wire.beBytes]), Wire.words16_sum_append _ _ (by simp [Wire.beBytes]),
        Wire.words16_sum_append _ _ (by simp [Wire.beBytes])]
      simp [Wire.words16]
    simp only [lift, bind_ok]
    step as ⟨i2, hi2⟩
    step as ⟨i4, hi4⟩
    step as ⟨v, hv⟩
    simp only [U32.cast_U64_val_eq, hlu, hpr] at hi2 hi4 hv
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  | V6 s d =>
    have m1 := words16_beBytes_mod 8 s.val
    have m2 := words16_beBytes_mod 8 d.val
    have m3 := words16_beBytes_mod 2 len.val
    have hs : s.val < 65536 ^ 8 := by
      have : s.val < 340282366920938463463374607431768211456 := by scalar_tac
      norm_num; omega
    have hd : d.val < 65536 ^ 8 := by
      have : d.val < 340282366920938463463374607431768211456 := by scalar_tac
      norm_num; omega
    rw [Nat.mod_eq_of_lt hs] at m1
    rw [Nat.mod_eq_of_lt hd] at m2
    rw [Nat.mod_eq_of_lt (by norm_num; omega : len.val < 65536 ^ 2)] at m3
    simp only [show 2 * 8 = 16 from rfl, show 2 * 2 = 4 from rfl] at m1 m2 m3
    have hw : (Wire.words16 (pseudoBytes (.V6 s d) len.val)).sum = (Wire.words16 (Wire.beBytes 16 s.val)).sum +
        (Wire.words16 (Wire.beBytes 16 d.val)).sum + (Wire.words16 (Wire.beBytes 4 len.val)).sum + 6 := by
      simp only [pseudoBytes]
      rw [Wire.words16_sum_append _ _ (by simp [Wire.beBytes]), Wire.words16_sum_append _ _ (by simp [Wire.beBytes]),
        Wire.words16_sum_append _ _ (by simp [Wire.beBytes])]
      simp [Wire.words16]
    step with quads_spec s as ⟨qs, hqs1, hqs2⟩
    step with quads_spec d as ⟨qd, hqd1, hqd2⟩
    simp only [lift, bind_ok]
    step as ⟨i2, hi2⟩
    step as ⟨i4, hi4⟩
    step as ⟨v, hv⟩
    simp only [hlu, hpr] at hi4 hv
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- A sum with its carries folded is the sum, modulo 65535. -/
theorem foldCarries_mod65535 (x : Nat) : Wire.foldCarries x % 65535 = x % 65535 := by
  rw [Wire.foldCarries_eq]
  split <;> omega

/-- Two 16-bit values are the same number in ones' complement exactly when
the first and the ones' sum of `A`, a positive sum of words, add up to a
multiple of 65535: the check RFC 1071 section 3 describes for a sum that
covers the checksum field. -/
theorem onesEq_mod (A c : Nat) (hA : 0 < A) (hc : c < 65536) :
    TcpProtoSpec.onesEq c (65535 - Wire.foldCarries A) = decide ((A + c) % 65535 = 0) := by
  rw [Wire.foldCarries_eq]
  split
  · omega
  · unfold TcpProtoSpec.onesEq
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega

/-! ## The fixed header -/

theorem be16At_tb (l : List U8) (i : Nat) (h : i + 2 ≤ l.length) :
    TcpProtoSpec.be16At (tb l) i = l[i]!.val * 256 + l[i + 1]!.val := by
  unfold TcpProtoSpec.be16At
  rw [byteAt_tb _ _ (by omega), byteAt_tb _ _ (by omega)]

theorem be32At_tb (l : List U8) (i : Nat) (h : i + 4 ≤ l.length) :
    TcpProtoSpec.be32At (tb l) i =
      ((l[i]!.val * 256 + l[i + 1]!.val) * 256 + l[i + 2]!.val) * 256 + l[i + 3]!.val := by
  unfold TcpProtoSpec.be32At
  rw [be16At_tb _ _ (by omega), be16At_tb _ _ (by omega)]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  ring

/-- What `fields` reads, as the spec reads the same octets. -/
structure FieldsOk (f : segment.Fields) (bs : TcpProtoSpec.Bytes) : Prop where
  src : f.source_port.val = TcpProtoSpec.be16At bs 0
  dst : f.destination_port.val = TcpProtoSpec.be16At bs 2
  seq : f.sequence.val = TcpProtoSpec.be32At bs 4
  ack : f.acknowledgment.val = TcpProtoSpec.be32At bs 8
  off : f.data_offset.val = TcpProtoSpec.byteAt bs 12 / 16
  res : f.reserved.val = TcpProtoSpec.byteAt bs 12 % 16
  flags : f.flags.val = TcpProtoSpec.byteAt bs 13
  win : f.window.val = TcpProtoSpec.be16At bs 14
  sum : f.checksum.val = TcpProtoSpec.be16At bs 16
  urg : f.urgent.val = TcpProtoSpec.be16At bs 18

theorem fields_spec (bytes : Slice U8) (h20 : 20 ≤ bytes.length) :
    segment.fields bytes ⦃ f => FieldsOk f (tb bytes.val) ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  unfold segment.fields
  step as ⟨off, hoff⟩
  step with be16_spec as ⟨a, ha⟩
  step with be16_spec as ⟨b, hb⟩
  step with be32_spec as ⟨c, hc⟩
  step with be32_spec as ⟨d, hd⟩
  step as ⟨e, he, he1⟩
  step as ⟨g, hg⟩
  step as ⟨k, hk⟩
  step with be16_spec as ⟨w, hw⟩
  step with be16_spec as ⟨x, hx⟩
  step with be16_spec as ⟨y, hy⟩
  have h12 : bytes.val[12]! = off := by
    simp [hoff, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 12 < bytes.val.length)]
  have h13 : bytes.val[13]! = k := by
    simp [hk, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 13 < bytes.val.length)]
  constructor
  · rw [ha, be16At_tb _ _ (by omega)]
  · rw [hb, be16At_tb _ _ (by omega)]
  · rw [hc, be32At_tb _ _ (by omega)]
  · rw [hd, be32At_tb _ _ (by omega)]
  · rw [he, byteAt_tb _ _ (by omega), h12, Nat.shiftRight_eq_div_pow]
  · show g.val = _
    rw [byteAt_tb _ _ (by omega), h12, hg, UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 4
  · rw [byteAt_tb _ _ (by omega), h13]
  · rw [hw, be16At_tb _ _ (by omega)]
  · rw [hx, be16At_tb _ _ (by omega)]
  · rw [hy, be16At_tb _ _ (by omega)]

/-! ## The whole segment -/

/-- `checksum_ok` is the spec's checksum test, `checksumOk`: the
pseudo-header and every octet of the segment, its checksum field included,
add up to a multiple of 65535 exactly when the field and the checksum the
spec computes are the same number in ones' complement (`onesEq_mod`). -/
theorem checksum_ok_spec (net : segment.Network) (bytes : Slice U8) (h20 : 20 ≤ bytes.length)
    (hmax : bytes.length ≤ TcpProtoSpec.maxSegmentLen (netOf net)) :
    segment.checksum_ok net bytes ⦃ b => b = TcpProtoSpec.checksumOk (netOf net) (tb bytes.val) ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  have hmx : TcpProtoSpec.maxSegmentLen (netOf net) ≤ 65535 := by
    cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
  have hlv : (Slice.len bytes).val = bytes.length := by simp
  unfold segment.checksum_ok
  step with pseudo_sum_spec net (Slice.len bytes) (by omega) as ⟨p, hp1, hp2, hp3, hp4⟩
  rw [hlv] at hp1 hp3
  step with internet_spec bytes as ⟨c, hc⟩
  simp only [lift, bind_ok]
  have hnot : (~~~c).val = 65535 - c.val := by
    show (~~~c.bv).toNat = _
    rw [BitVec.toNat_not]; rfl
  have hfrom := core.convert.num.FromU64U16.from_val_eq (~~~c)
  have hos : Wire.onesSum bytes.val = Wire.foldCarries (Wire.words16 bytes.val).sum := rfl
  have hos1 := Wire.foldCarries_lt (Wire.words16 bytes.val).sum
  have hic : Wire.internetChecksum bytes.val = 65535 - Wire.onesSum bytes.val := rfl
  step as ⟨sum, hsum⟩
  step with of_total_spec sum as ⟨st, hodd, hst⟩
  step with value_spec st as ⟨val, hval⟩
  have hB : (Wire.words16 bytes.val).sum = (Wire.words16 (bytes.val.take 16 ++ bytes.val.drop 18)).sum +
      (bytes.val[16]!.val * 256 + bytes.val[17]!.val) := by
    have hd : bytes.val.drop 16 = bytes.val[16]! :: bytes.val[17]! :: bytes.val.drop 18 := by
      rw [drop_cons_bang _ 16 (by omega), drop_cons_bang _ 17 (by omega)]
    conv_lhs => rw [← List.take_append_drop 16 bytes.val, hd]
    have h16 : (bytes.val.take 16).length = 16 := by simp; omega
    rw [Wire.words16_sum_append _ _ (by rw [h16]), Wire.words16_sum_append _ _ (by rw [h16])]
    simp only [Wire.words16, List.sum_cons]
    omega
  have hcomp : TcpProtoSpec.computedChecksum (netOf net) (tb bytes.val) =
      65535 - Wire.foldCarries ((Wire.words16 (pseudoBytes net bytes.length)).sum +
        (Wire.words16 (bytes.val.take 16 ++ bytes.val.drop 18)).sum) := by
    unfold TcpProtoSpec.computedChecksum TcpProtoSpec.onesComplement
    rw [zeroField_tb _ (by omega), tb_length, ← pseudoBytes_tb,
      show ∀ A B : List U8, tb A ++ tb B = tb (A ++ B) from fun A B => by simp [tb], onesSum_tb]
    unfold Wire.onesSum
    rw [words16_zero_field _ _ (pseudoBytes_even _ _) (by omega), List.append_assoc,
      Wire.words16_sum_append _ _ (pseudoBytes_even _ _), hav]
  have h16 := u8_lt bytes.val[16]!
  have h17 := u8_lt bytes.val[17]!
  have hck : (TcpProtoSpec.parseHeader (tb bytes.val)).checksum.toNat =
      bytes.val[16]!.val * 256 + bytes.val[17]!.val := by
    simp only [TcpProtoSpec.parseHeader]
    rw [be16At_tb _ _ (by omega)]
    show (UInt16.ofNat (bytes.val[16]!.val * 256 + bytes.val[17]!.val)).toNat = _
    rw [UInt16.toNat_ofNat_of_lt' (by simp only [UInt16.size]; omega)]
  rw [hic, hos] at hc
  rw [TcpProtoSpec.checksumOk, hck, hcomp, onesEq_mod _ _ (by omega) (by omega)]
  have hf := foldCarries_mod65535 (Wire.words16 bytes.val).sum
  have hsumv : sum.val = p.val + Wire.foldCarries (Wire.words16 bytes.val).sum := by
    rw [hsum, hfrom, hnot, hc]; omega
  have hm : sum.val % 65535 = ((Wire.words16 (pseudoBytes net bytes.length)).sum +
      (Wire.words16 (bytes.val.take 16 ++ bytes.val.drop 18)).sum +
        (bytes.val[16]!.val * 256 + bytes.val[17]!.val)) % 65535 := by
    rw [hsumv, Nat.add_mod, hp1, hf, ← Nat.add_mod, hB, Nat.add_assoc]
  have hval' : val.val = 65535 - Wire.foldCarries sum.val := by
    rw [hval]; unfold pendingSum; rw [hodd, hst]
  have hfc_eq := Wire.foldCarries_eq sum.val
  have hsum_pos : 0 < sum.val := by omega
  have hval_iff : val = 0#u16 ↔ sum.val % 65535 = 0 := by
    have hne : sum.val ≠ 0 := by omega
    simp only [hne, ↓reduceIte] at hfc_eq
    constructor
    · intro h0
      have hv0 : val.val = 0 := by rw [h0]; rfl
      have hfc65 : Wire.foldCarries sum.val = 65535 := by
        have := Wire.foldCarries_lt sum.val; omega
      omega
    · intro hmod
      have hfc65 : Wire.foldCarries sum.val = 65535 := by omega
      apply UScalar.eq_of_val_eq
      change val.val = 0
      omega
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hval_iff, hm]

theorem options_general_spec (area : Slice U8) (h40 : area.length ≤ 40) :
    segment.options_general area ⦃ r => OptOut [] r (TcpProtoSpec.parseOptions (tb area.val)) ⦄ := by
  unfold segment.options_general
  step with absent_spec as ⟨s, hs, hi⟩
  have := options_loop_spec area h40 _ s [] 0#usize rfl (by simp) hs hi
  simpa using this

theorem options_spec (area : Slice U8) (h40 : area.length ≤ 40) :
    segment.options area ⦃ r => OptOut [] r (TcpProtoSpec.parseOptions (tb area.val)) ⦄ := by
  have hav : area.val.length = area.length := rfl
  unfold segment.options
  step as ⟨empty, hempty⟩
  by_cases hemp : area.length = 0
  · have hbt : empty = true := by rw [hempty]; exact hemp
    simp only [hbt, ↓reduceIte]
    step with absent_spec as ⟨s, hs, _⟩
    have hnil : area.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil]
    simp [tb, TcpProtoSpec.parseOptions, OptOut, hs]
  · have hbf : empty = false := by
      cases he : empty
      · rfl
      · exfalso; exact hemp (hempty.mp he)
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    by_cases h12 : area.length = 12
    · have hlen12 : Slice.len area = 12#usize := UScalar.eq_of_val_eq (by simpa using h12)
      simp only [hlen12, ↓reduceIte]
      step with be16_spec area 0#usize (by scalar_tac) as ⟨w0, hw0⟩
      step with be16_spec area 10#usize (by scalar_tac) as ⟨w10, hw10⟩
      by_cases hcase1 : w0 = 2058#u16 ∧ w10 = 0#u16
      · obtain ⟨hc0, hc10⟩ := hcase1
        simp only [hc0, hc10, decide_true, Bool.and_self, ↓reduceIte]
        step with be64_in_spec area 2#usize (by scalar_tac) as ⟨stamps, hstamps⟩
        step with absent_spec as ⟨s, hs, _⟩
        step as ⟨sh, hsh, _⟩
        simp only [lift, bind_ok, WP.spec_ok]
        have hw0' : w0.val = area.val[0]!.val * 256 + area.val[1]!.val := by simpa using hw0
        have hw10' : w10.val = area.val[10]!.val * 256 + area.val[11]!.val := by simpa using hw10
        have hb0 : area.val[0]!.val = 8 := by
          have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have : w0.val = 2058 := by rw [hc0]; rfl
          omega
        have hb1 : area.val[1]!.val = 10 := by
          have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have : w0.val = 2058 := by rw [hc0]; rfl
          omega
        have hb10 : area.val[10]!.val = 0 := by
          have := u8_lt area.val[10]!; have := u8_lt area.val[11]!; have : w10.val = 0 := by rw [hc10]; rfl
          omega
        have hb11 : area.val[11]!.val = 0 := by
          have := u8_lt area.val[10]!; have := u8_lt area.val[11]!; have : w10.val = 0 := by rw [hc10]; rfl
          omega
        have halist : area.val = [area.val[0]!, area.val[1]!, area.val[2]!, area.val[3]!, area.val[4]!,
            area.val[5]!, area.val[6]!, area.val[7]!, area.val[8]!, area.val[9]!, area.val[10]!, area.val[11]!] := by
          rcases h12' : area.val with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
          all_goals simp_all [List.length]
        obtain ⟨hl, hr⟩ := halves stamps.val _ _ _ _ _ _ _ _ (u8_lt _) (u8_lt _) (u8_lt _) (u8_lt _)
          (u8_lt _) (u8_lt _) (u8_lt _) (u8_lt _) hstamps
        have hlv : (UScalar.cast UScalarTy.U32 sh).val = ((area.val[2]!.val * 256 + area.val[3]!.val) * 256 +
            area.val[4]!.val) * 256 + area.val[5]!.val := by
          rw [UScalar.cast_val_eq, hsh, div_shift32, pow_u32]; exact hl
        have hrv : (UScalar.cast UScalarTy.U32 stamps).val = ((area.val[6]!.val * 256 + area.val[7]!.val) * 256 +
            area.val[8]!.val) * 256 + area.val[9]!.val := by
          rw [UScalar.cast_val_eq, pow_u32]; exact hr
        have hpo : TcpProtoSpec.parseOptions (tb area.val) =
            .ok [.timestamps (UInt32.ofNat (UScalar.cast .U32 sh).val) (UInt32.ofNat (UScalar.cast .U32 stamps).val)] := by
          conv_lhs => rw [halist]
          simp only [tb, List.map_cons, List.map_nil]
          have hu0 : UInt8.ofNat area.val[0]!.val = 8 := by rw [hb0]; rfl
          have hu1 : UInt8.ofNat area.val[1]!.val = 10 := by rw [hb1]; rfl
          have hu10 : UInt8.ofNat area.val[10]!.val = 0 := by rw [hb10]; rfl
          have hu11 : UInt8.ofNat area.val[11]!.val = 0 := by rw [hb11]; rfl
          rw [hu0, hu1, hu10, hu11]
          rw [TcpProtoSpec.parseOptions.eq_3]
          have h10 : UInt8.toNat 10 - 2 = 8 := rfl
          simp (config := {decide := true}) only [
            List.length_cons, List.length_nil, ↓reduceIte, h10,
            List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
          rw [TcpProtoSpec.parseOptions.eq_3]
          simp (config := {decide := true}) only [
            ↓reduceIte, TcpProtoSpec.decodeOption,
            TcpProtoSpec.be32At, TcpProtoSpec.be16At, TcpProtoSpec.byteAt, List.getD_cons_zero,
            List.getD_cons_succ, toNat_ofNat_u8]
          rw [hlv, hrv]
          exact congrArg Except.ok (congrArg (fun x => [x])
            (congrArg₂ TcpProtoSpec.TcpOption.timestamps
              (congrArg UInt32.ofNat (by omega))
              (congrArg UInt32.ofNat (by omega))))
        rw [hpo]
        simp only [OptOut, List.nil_append]
        have hnone : s.timestamps = none := by
          obtain ⟨_, _, c, _, _, _⟩ := hs; cases ht : s.timestamps <;> simp [tsOf, ht] at c ⊢
        exact rep_ts_none hs hnone rfl
      · have hbf1 : (decide (w0 = 2058#u16) && decide (w10 = 0#u16)) = false := by
          by_cases h1 : w0 = 2058#u16 <;> by_cases h2 : w10 = 0#u16
          · exact False.elim (hcase1 ⟨h1, h2⟩)
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        simp only [hbf1, Bool.false_eq_true, ↓reduceIte]
        step with be32_spec area 0#usize (by scalar_tac) as ⟨w32, hw32⟩
        by_cases hcase2 : w32 = 16844810#u32
        · simp only [hcase2, ↓reduceIte]
          step with be64_in_spec area 4#usize (by scalar_tac) as ⟨stamps, hstamps⟩
          step with absent_spec as ⟨s, hs, _⟩
          step as ⟨sh, hsh, _⟩
          simp only [lift, bind_ok, WP.spec_ok]
          have hw32' : w32.val = ((area.val[0]!.val * 256 + area.val[1]!.val) * 256 + area.val[2]!.val) * 256 + area.val[3]!.val := by
            simpa using hw32
          have hwv : w32.val = 16844810 := by rw [hcase2]; rfl
          have hb0 : area.val[0]!.val = 1 := by
            have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have := u8_lt area.val[2]!; have := u8_lt area.val[3]!
            omega
          have hb1 : area.val[1]!.val = 1 := by
            have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have := u8_lt area.val[2]!; have := u8_lt area.val[3]!
            omega
          have hb2 : area.val[2]!.val = 8 := by
            have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have := u8_lt area.val[2]!; have := u8_lt area.val[3]!
            omega
          have hb3 : area.val[3]!.val = 10 := by
            have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have := u8_lt area.val[2]!; have := u8_lt area.val[3]!
            omega
          have halist : area.val = [area.val[0]!, area.val[1]!, area.val[2]!, area.val[3]!, area.val[4]!,
              area.val[5]!, area.val[6]!, area.val[7]!, area.val[8]!, area.val[9]!, area.val[10]!, area.val[11]!] := by
            rcases h12' : area.val with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
            all_goals simp_all [List.length]
          obtain ⟨hl, hr⟩ := halves stamps.val _ _ _ _ _ _ _ _ (u8_lt _) (u8_lt _) (u8_lt _) (u8_lt _)
            (u8_lt _) (u8_lt _) (u8_lt _) (u8_lt _) hstamps
          have hlv : (UScalar.cast UScalarTy.U32 sh).val = ((area.val[4]!.val * 256 + area.val[5]!.val) * 256 +
              area.val[6]!.val) * 256 + area.val[7]!.val := by
            rw [UScalar.cast_val_eq, hsh, div_shift32, pow_u32]; exact hl
          have hrv : (UScalar.cast UScalarTy.U32 stamps).val = ((area.val[8]!.val * 256 + area.val[9]!.val) * 256 +
              area.val[10]!.val) * 256 + area.val[11]!.val := by
            rw [UScalar.cast_val_eq, pow_u32]; exact hr
          have hpo : TcpProtoSpec.parseOptions (tb area.val) =
              .ok [.timestamps (UInt32.ofNat (UScalar.cast .U32 sh).val) (UInt32.ofNat (UScalar.cast .U32 stamps).val)] := by
            conv_lhs => rw [halist]
            simp only [tb, List.map_cons, List.map_nil]
            have hu0 : UInt8.ofNat area.val[0]!.val = 1 := by rw [hb0]; rfl
            have hu1 : UInt8.ofNat area.val[1]!.val = 1 := by rw [hb1]; rfl
            have hu2 : UInt8.ofNat area.val[2]!.val = 8 := by rw [hb2]; rfl
            have hu3 : UInt8.ofNat area.val[3]!.val = 10 := by rw [hb3]; rfl
            rw [hu0, hu1, hu2, hu3]
            rw [TcpProtoSpec.parseOptions.eq_3]
            simp (config := {decide := true}) only [↓reduceIte]
            rw [TcpProtoSpec.parseOptions.eq_3]
            simp (config := {decide := true}) only [↓reduceIte]
            rw [TcpProtoSpec.parseOptions.eq_3]
            have h10 : UInt8.toNat 10 - 2 = 8 := rfl
            simp (config := {decide := true}) only [
              List.length_cons, List.length_nil, ↓reduceIte, h10,
              List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
            rw [TcpProtoSpec.parseOptions.eq_1]
            simp (config := {decide := true}) only [TcpProtoSpec.decodeOption,
              TcpProtoSpec.be32At, TcpProtoSpec.be16At, TcpProtoSpec.byteAt, List.getD_cons_zero,
              List.getD_cons_succ, toNat_ofNat_u8]
            rw [hlv, hrv]
            exact congrArg Except.ok (congrArg (fun x => [x])
              (congrArg₂ TcpProtoSpec.TcpOption.timestamps
                (congrArg UInt32.ofNat (by omega))
                (congrArg UInt32.ofNat (by omega))))
          rw [hpo]
          simp only [OptOut, List.nil_append]
          have hnone : s.timestamps = none := by
            obtain ⟨_, _, c, _, _, _⟩ := hs; cases ht : s.timestamps <;> simp [tsOf, ht] at c ⊢
          exact rep_ts_none hs hnone rfl
        · simp only [hcase2, ↓reduceIte]
          exact options_general_spec area h40
    · have hne12 : Slice.len area ≠ 12#usize := by intro h; apply h12; have := congrArg UScalar.val h; simpa using this
      simp only [hne12, ↓reduceIte]
      exact options_general_spec area h40

/-- Both timestamp shortcuts and the general receive parser select the exact
first values of the tolerated option stream. -/
theorem options_received_spec (area : Slice U8) (h40 : area.length ≤ 40) :
    segment.options_received area ⦃ result =>
      ∃ options, TcpProtoSpec.OptionsTolerated (tb area.val) options ∧ Rep result options ⦄ := by
  have hav : area.val.length = area.length := rfl
  unfold segment.options_received
  step as ⟨empty, hempty⟩
  by_cases hemp : area.length = 0
  · have hbt : empty = true := by rw [hempty]; exact hemp
    simp only [hbt, ↓reduceIte]
    step with absent_spec as ⟨s, hs, _⟩
    have hnil : area.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil]
    exact ⟨[], .nil, hs⟩
  · have hbf : empty = false := by
      cases he : empty
      · rfl
      · exfalso; exact hemp (hempty.mp he)
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    by_cases h12 : area.length = 12
    · have hlen12 : Slice.len area = 12#usize := UScalar.eq_of_val_eq (by simpa using h12)
      simp only [hlen12, ↓reduceIte]
      step with be16_spec area 0#usize (by scalar_tac) as ⟨w0, hw0⟩
      step as ⟨w10, hw10⟩
      by_cases hcase1 : w0 = 2058#u16 ∧ w10 = segment.EOL
      · obtain ⟨hc0, hc10⟩ := hcase1
        simp only [hc0, hc10, decide_true, Bool.and_self, ↓reduceIte]
        step with be64_in_spec area 2#usize (by scalar_tac) as ⟨stamps, hstamps⟩
        step with absent_spec as ⟨s, hs, _⟩
        step as ⟨sh, hsh, _⟩
        simp only [lift, bind_ok, WP.spec_ok]
        have hw0' : w0.val = area.val[0]!.val * 256 + area.val[1]!.val := by simpa using hw0
        have hb0 : area.val[0]!.val = 8 := by
          have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have : w0.val = 2058 := by rw [hc0]; rfl
          omega
        have hb1 : area.val[1]!.val = 10 := by
          have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have : w0.val = 2058 := by rw [hc0]; rfl
          omega
        have hb10 : area.val[10]!.val = 0 := by
          have same : area.val[10]! = w10 := by
            simp [hw10, List.getElem!_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : 10 < area.val.length)]
          rw [same, hc10, segment.EOL]
          rfl
        have halist : area.val = [area.val[0]!, area.val[1]!, area.val[2]!, area.val[3]!, area.val[4]!,
            area.val[5]!, area.val[6]!, area.val[7]!, area.val[8]!, area.val[9]!, area.val[10]!, area.val[11]!] := by
          rcases h12' : area.val with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
          all_goals simp_all [List.length]
        obtain ⟨hl, hr⟩ := halves stamps.val _ _ _ _ _ _ _ _ (u8_lt _) (u8_lt _) (u8_lt _) (u8_lt _)
          (u8_lt _) (u8_lt _) (u8_lt _) (u8_lt _) hstamps
        have hlv : (UScalar.cast UScalarTy.U32 sh).val = ((area.val[2]!.val * 256 + area.val[3]!.val) * 256 +
            area.val[4]!.val) * 256 + area.val[5]!.val := by
          rw [UScalar.cast_val_eq, hsh, div_shift32, pow_u32]; exact hl
        have hrv : (UScalar.cast UScalarTy.U32 stamps).val = ((area.val[6]!.val * 256 + area.val[7]!.val) * 256 +
            area.val[8]!.val) * 256 + area.val[9]!.val := by
          rw [UScalar.cast_val_eq, pow_u32]; exact hr
        refine ⟨[.timestamps (UInt32.ofNat (UScalar.cast .U32 sh).val)
          (UInt32.ofNat (UScalar.cast .U32 stamps).val)], ?_, ?_⟩
        · rw [halist]
          simp only [tb, List.map_cons, List.map_nil]
          have hu0 : UInt8.ofNat area.val[0]!.val = 8 := by rw [hb0]; rfl
          have hu1 : UInt8.ofNat area.val[1]!.val = 10 := by rw [hb1]; rfl
          have hu10 : UInt8.ofNat area.val[10]!.val = 0 := by rw [hb10]; rfl
          rw [hu0, hu1, hu10]
          have decoded : TcpProtoSpec.decodeOption 8
              [UInt8.ofNat area.val[2]!.val, UInt8.ofNat area.val[3]!.val,
               UInt8.ofNat area.val[4]!.val, UInt8.ofNat area.val[5]!.val,
               UInt8.ofNat area.val[6]!.val, UInt8.ofNat area.val[7]!.val,
               UInt8.ofNat area.val[8]!.val, UInt8.ofNat area.val[9]!.val] =
              .timestamps (UInt32.ofNat (UScalar.cast .U32 sh).val)
                (UInt32.ofNat (UScalar.cast .U32 stamps).val) := by
            simp (config := {decide := true}) only [TcpProtoSpec.decodeOption,
              ↓reduceIte,
              TcpProtoSpec.be32At, TcpProtoSpec.be16At, TcpProtoSpec.byteAt,
              List.getD_cons_zero, List.getD_cons_succ, toNat_ofNat_u8]
            rw [hlv, hrv]
            exact congrArg₂ TcpProtoSpec.TcpOption.timestamps
              (congrArg UInt32.ofNat (by omega)) (congrArg UInt32.ofNat (by omega))
          rw [← decoded]
          exact TcpProtoSpec.OptionsTolerated.option (by decide) (by decide)
            (by decide) (by change 8 ≤ 10; omega) (by decide) (.eol _)
        · have hnone : s.timestamps = none := by
            obtain ⟨_, _, c, _, _, _⟩ := hs; cases ht : s.timestamps <;> simp [tsOf, ht] at c ⊢
          exact rep_ts_none hs hnone rfl
      · have hbf1 : (decide (w0 = 2058#u16) && decide (w10 = segment.EOL)) = false := by
          by_cases h1 : w0 = 2058#u16 <;> by_cases h2 : w10 = segment.EOL
          · exact False.elim (hcase1 ⟨h1, h2⟩)
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        simp only [hbf1, Bool.false_eq_true, ↓reduceIte]
        step with be32_spec area 0#usize (by scalar_tac) as ⟨w32, hw32⟩
        by_cases hcase2 : w32 = 16844810#u32
        · simp only [hcase2, ↓reduceIte]
          step with be64_in_spec area 4#usize (by scalar_tac) as ⟨stamps, hstamps⟩
          step with absent_spec as ⟨s, hs, _⟩
          step as ⟨sh, hsh, _⟩
          simp only [lift, bind_ok, WP.spec_ok]
          have hw32' : w32.val = ((area.val[0]!.val * 256 + area.val[1]!.val) * 256 + area.val[2]!.val) * 256 + area.val[3]!.val := by
            simpa using hw32
          have hwv : w32.val = 16844810 := by rw [hcase2]; rfl
          have hb0 : area.val[0]!.val = 1 := by
            have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have := u8_lt area.val[2]!; have := u8_lt area.val[3]!
            omega
          have hb1 : area.val[1]!.val = 1 := by
            have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have := u8_lt area.val[2]!; have := u8_lt area.val[3]!
            omega
          have hb2 : area.val[2]!.val = 8 := by
            have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have := u8_lt area.val[2]!; have := u8_lt area.val[3]!
            omega
          have hb3 : area.val[3]!.val = 10 := by
            have := u8_lt area.val[0]!; have := u8_lt area.val[1]!; have := u8_lt area.val[2]!; have := u8_lt area.val[3]!
            omega
          have halist : area.val = [area.val[0]!, area.val[1]!, area.val[2]!, area.val[3]!, area.val[4]!,
              area.val[5]!, area.val[6]!, area.val[7]!, area.val[8]!, area.val[9]!, area.val[10]!, area.val[11]!] := by
            rcases h12' : area.val with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
            all_goals simp_all [List.length]
          obtain ⟨hl, hr⟩ := halves stamps.val _ _ _ _ _ _ _ _ (u8_lt _) (u8_lt _) (u8_lt _) (u8_lt _)
            (u8_lt _) (u8_lt _) (u8_lt _) (u8_lt _) hstamps
          have hlv : (UScalar.cast UScalarTy.U32 sh).val = ((area.val[4]!.val * 256 + area.val[5]!.val) * 256 +
              area.val[6]!.val) * 256 + area.val[7]!.val := by
            rw [UScalar.cast_val_eq, hsh, div_shift32, pow_u32]; exact hl
          have hrv : (UScalar.cast UScalarTy.U32 stamps).val = ((area.val[8]!.val * 256 + area.val[9]!.val) * 256 +
              area.val[10]!.val) * 256 + area.val[11]!.val := by
            rw [UScalar.cast_val_eq, pow_u32]; exact hr
          refine ⟨[.timestamps (UInt32.ofNat (UScalar.cast .U32 sh).val)
            (UInt32.ofNat (UScalar.cast .U32 stamps).val)], ?_, ?_⟩
          · rw [halist]
            simp only [tb, List.map_cons, List.map_nil]
            have hu0 : UInt8.ofNat area.val[0]!.val = 1 := by rw [hb0]; rfl
            have hu1 : UInt8.ofNat area.val[1]!.val = 1 := by rw [hb1]; rfl
            have hu2 : UInt8.ofNat area.val[2]!.val = 8 := by rw [hb2]; rfl
            have hu3 : UInt8.ofNat area.val[3]!.val = 10 := by rw [hb3]; rfl
            rw [hu0, hu1, hu2, hu3]
            have decoded : TcpProtoSpec.decodeOption 8
                [UInt8.ofNat area.val[4]!.val, UInt8.ofNat area.val[5]!.val,
                 UInt8.ofNat area.val[6]!.val, UInt8.ofNat area.val[7]!.val,
                 UInt8.ofNat area.val[8]!.val, UInt8.ofNat area.val[9]!.val,
                 UInt8.ofNat area.val[10]!.val, UInt8.ofNat area.val[11]!.val] =
                .timestamps (UInt32.ofNat (UScalar.cast .U32 sh).val)
                  (UInt32.ofNat (UScalar.cast .U32 stamps).val) := by
              simp (config := {decide := true}) only [TcpProtoSpec.decodeOption,
                ↓reduceIte,
                TcpProtoSpec.be32At, TcpProtoSpec.be16At, TcpProtoSpec.byteAt,
                List.getD_cons_zero, List.getD_cons_succ, toNat_ofNat_u8]
              rw [hlv, hrv]
              exact congrArg₂ TcpProtoSpec.TcpOption.timestamps
                (congrArg UInt32.ofNat (by omega)) (congrArg UInt32.ofNat (by omega))
            rw [← decoded]
            exact .nop (.nop (TcpProtoSpec.OptionsTolerated.option (by decide) (by decide)
              (by decide) (by change 8 ≤ 8; omega) (by decide) .nil))
          · have hnone : s.timestamps = none := by
              obtain ⟨_, _, c, _, _, _⟩ := hs; cases ht : s.timestamps <;> simp [tsOf, ht] at c ⊢
            exact rep_ts_none hs hnone rfl
        · simp only [hcase2, ↓reduceIte]
          exact options_received_general_spec area h40
    · have hne12 : Slice.len area ≠ 12#usize := by intro h; apply h12; have := congrArg UScalar.val h; simpa using this
      simp only [hne12, ↓reduceIte]
      exact options_received_general_spec area h40

/-- The header fields of the translation as the spec's header. -/
def hdrOf (f : segment.Fields) : TcpProtoSpec.Header :=
  { srcPort := UInt16.ofNat f.source_port.val, dstPort := UInt16.ofNat f.destination_port.val,
    seq := UInt32.ofNat f.sequence.val, ack := UInt32.ofNat f.acknowledgment.val,
    dataOffset := f.data_offset.val, reserved := f.reserved.val,
    flags := TcpProtoSpec.Flags.ofNat f.flags.val, window := UInt16.ofNat f.window.val,
    checksum := UInt16.ofNat f.checksum.val, urgent := UInt16.ofNat f.urgent.val }

theorem hdrOf_eq (f : segment.Fields) (bs : TcpProtoSpec.Bytes) (h : FieldsOk f bs) :
    hdrOf f = TcpProtoSpec.parseHeader bs := by
  obtain ⟨a, b, c, d, e, g, k, w, x, y⟩ := h
  simp only [hdrOf, TcpProtoSpec.parseHeader, a, b, c, d, e, g, k, w, x, y]

/-- The translation's result on a segment against the spec's. -/
def DecOut (bytes : List U8) :
    core.result.Result segment.Decoded segment.DecodeError →
      Except TcpProtoSpec.DecodeError TcpProtoSpec.Segment → Prop
  | .Ok d, .ok seg => hdrOf d.fields = seg.header ∧ Rep d.options seg.options ∧
      seg.data = tb (bytes.drop (4 * d.fields.data_offset.val))
  | .Err e, .error e' => errOf e = e'
  | _, _ => False

/-- One permitted outcome for the receive path, including the options
and data of the same segment. -/
def ReceivedOut (net : segment.Network) (bytes : List U8) :
    core.result.Result segment.Decoded segment.DecodeError → Prop
  | .Err e => TcpProtoSpec.Received (netOf net) (tb bytes) (.drop (errOf e))
  | .Ok d => ∃ seg, TcpProtoSpec.Received (netOf net) (tb bytes) (.accept seg) ∧
      seg.header = hdrOf d.fields ∧ seg.data = tb (bytes.drop (4 * d.fields.data_offset.val)) ∧
      Rep d.options seg.options

/-- Both readers make the same checks up to the option area. Only the
strict reader reports option errors. -/
private theorem decode_specs (net : segment.Network) (bytes : Slice U8) :
    (segment.decode net bytes ⦃ r => DecOut bytes.val r (TcpProtoSpec.decode (netOf net) (tb bytes.val)) ⦄) ∧
    (segment.decode_received net bytes ⦃ r => ReceivedOut net bytes.val r ⦄) := by
  have hav : bytes.val.length = bytes.length := rfl
  have hlen : (tb bytes.val).length = bytes.length := tb_length _
  unfold segment.decode segment.decode_received TcpProtoSpec.decode
  simp only [tb_length]
  by_cases h20 : bytes.length < 20
  · have : Slice.len bytes < segment.FIXED_LEN := by simp [segment.FIXED_LEN_eq]; scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, TcpProtoSpec.fixedHeaderLen, hav, h20]
    have short : (tb bytes.val).length < 20 := by omega
    exact ⟨rfl, short⟩
  · have : ¬ Slice.len bytes < segment.FIXED_LEN := by simp [segment.FIXED_LEN_eq]; scalar_tac
    simp only [this, ↓reduceIte, TcpProtoSpec.fixedHeaderLen, hav, h20]
    obtain ⟨m, hm, hmv⟩ : ∃ m, segment.max_segment_len net = ok m ∧
        m.val = TcpProtoSpec.maxSegmentLen (netOf net) := by
      cases net <;> exact ⟨_, rfl, by simp [netOf, TcpProtoSpec.maxSegmentLen]⟩
    rw [hm]
    simp only [bind_ok]
    by_cases hlong : TcpProtoSpec.maxSegmentLen (netOf net) < bytes.length
    · have : m < Slice.len bytes := by scalar_tac
      simp only [this, ↓reduceIte, WP.spec_ok, hlong]
      have long : TcpProtoSpec.maxSegmentLen (netOf net) < (tb bytes.val).length := by omega
      exact ⟨rfl, long⟩
    · have : ¬ m < Slice.len bytes := by scalar_tac
      simp only [this, ↓reduceIte, hlong]
      have fixed : 20 ≤ (tb bytes.val).length := by omega
      obtain ⟨offByte, hbyte, hoffByte⟩ := ok_of_spec
        (Slice.index_usize_spec bytes 12#usize (by show 12 < bytes.length; omega))
      obtain ⟨data_offset, hoff, hdo_shr, -⟩ := ok_of_spec
        (UScalar.ShiftRight_IScalar_spec offByte 4#i32 (by decide) (by decide))
      change data_offset.val = offByte.val >>> 4 at hdo_shr
      simp only [hbyte, hoff, bind_ok]
      have h12 : bytes.val[12]! = offByte := by
        simp [hoffByte, List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : 12 < bytes.val.length)]
      have hdo_val : data_offset.val = (TcpProtoSpec.parseHeader (tb bytes.val)).dataOffset := by
        simp only [TcpProtoSpec.parseHeader]
        rw [hdo_shr, Nat.shiftRight_eq_div_pow, byteAt_tb _ _ (by omega), h12]
      have hoff16 : data_offset.val < 16 := by
        rw [hdo_shr, Nat.shiftRight_eq_div_pow]; have := u8_lt offByte; omega
      by_cases h5 : data_offset.val < 5
      · have : data_offset < 5#u8 := by scalar_tac
        have h5' : (TcpProtoSpec.parseHeader (tb bytes.val)).dataOffset < 5 := by omega
        simp only [this, ↓reduceIte, WP.spec_ok, h5']
        exact ⟨rfl, fixed, h5'⟩
      · have : ¬ data_offset < 5#u8 := by scalar_tac
        have h5' : ¬ (TcpProtoSpec.parseHeader (tb bytes.val)).dataOffset < 5 := by omega
        simp only [this, ↓reduceIte, h5']
        simp only [lift, bind_ok]
        have hcast : (UScalar.cast .Usize data_offset).val = data_offset.val := by scalar_tac
        obtain ⟨hl, hmul, hhl⟩ := ok_of_spec
          (UScalar.mul_spec (x := 4#usize) (y := UScalar.cast .Usize data_offset) (by scalar_tac))
        simp only [hmul, bind_ok]
        have hhlv : hl.val = 4 * data_offset.val := by simpa [hcast] using hhl
        by_cases hbey : bytes.length < 4 * data_offset.val
        · have : Slice.len bytes < hl := by scalar_tac
          have hbey' : bytes.length < 4 * (TcpProtoSpec.parseHeader (tb bytes.val)).dataOffset := by omega
          simp only [this, ↓reduceIte, WP.spec_ok, hbey']
          rw [← hlen] at hbey'
          exact ⟨rfl, fixed, hbey'⟩
        · have : ¬ Slice.len bytes < hl := by scalar_tac
          have hbey' : ¬ bytes.length < 4 * (TcpProtoSpec.parseHeader (tb bytes.val)).dataOffset := by omega
          simp only [this, ↓reduceIte, hbey']
          obtain ⟨b, hcheck, hb⟩ := ok_of_spec (checksum_ok_spec net bytes (by omega) (by omega))
          simp only [hcheck, bind_ok, ← hb]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, Bool.not_false]
            exact ⟨rfl, fixed, hb.symm⟩
          · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
            obtain ⟨f, hfields, hf⟩ := ok_of_spec (fields_spec bytes (by omega))
            have hh := hdrOf_eq f _ hf
            have hfoff : f.data_offset.val = data_offset.val := by
              have : (hdrOf f).dataOffset = (TcpProtoSpec.parseHeader (tb bytes.val)).dataOffset := by rw [hh]
              change f.data_offset.val = _ at this
              omega
            have hF := segment.FIXED_LEN_val
            obtain ⟨sl, hslice, hsl, hlength⟩ := ok_of_spec
              (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
                { start := segment.FIXED_LEN, «end» := hl } bytes
                (by show segment.FIXED_LEN.val ≤ hl.val; omega) (by show hl.val ≤ bytes.length; omega))
            simp only [hfields, bind_ok, Slice.index_SliceIndexRangeUsizeSliceInst, hslice]
            have hHL : TcpProtoSpec.headerLen (tb bytes.val) = hl.val := by
              unfold TcpProtoSpec.headerLen; rw [← hf.off]; omega
            have hsv : tb sl.val = TcpProtoSpec.optionArea (tb bytes.val) := by
              rw [hsl, TcpProtoSpec.optionArea, hHL, hF, List.slice, ← tb_drop, ← tb_take]
              rfl
            have h40 : sl.length ≤ 40 := by
              change sl.length = hl.val - segment.FIXED_LEN.val at hlength
              omega
            have hpay : TcpProtoSpec.payload (tb bytes.val) = tb (bytes.val.drop (4 * f.data_offset.val)) := by
              rw [TcpProtoSpec.payload, hHL, tb_drop]; congr 1; omega
            constructor
            · step with options_spec sl h40 as ⟨r, hr⟩
              rw [hsv] at hr
              cases r with
              | Ok o =>
                simp only [WP.spec_ok]
                cases hpo : TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea (tb bytes.val)) with
                | ok os =>
                  rw [hpo] at hr
                  simp only [OptOut, List.nil_append] at hr
                  exact ⟨hh, hr, hpay⟩
                | error e => rw [hpo] at hr; simp [OptOut] at hr
              | Err e =>
                simp only [WP.spec_ok]
                cases hpo : TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea (tb bytes.val)) with
                | ok os => rw [hpo] at hr; simp [OptOut] at hr
                | error e' =>
                  rw [hpo] at hr
                  simp only [OptOut] at hr
                  exact hr
            · step with options_received_spec sl h40 as ⟨opts, os, tolerated, rep⟩
              rw [hsv] at tolerated
              simp only [ReceivedOut]
              refine ⟨{ header := TcpProtoSpec.parseHeader (tb bytes.val), options := os,
                        data := TcpProtoSpec.payload (tb bytes.val) }, ?_, hh.symm, hpay, rep⟩
              exact ⟨fixed, by omega, by omega, by omega,
                hb.symm, rfl, rfl, tolerated⟩

theorem decode_spec (net : segment.Network) (bytes : Slice U8) :
    segment.decode net bytes ⦃ r => DecOut bytes.val r (TcpProtoSpec.decode (netOf net) (tb bytes.val)) ⦄ :=
  (decode_specs net bytes).1

theorem decode_received_spec (net : segment.Network) (bytes : Slice U8) :
    segment.decode_received net bytes ⦃ r => ReceivedOut net bytes.val r ⦄ :=
  (decode_specs net bytes).2

end TcpSegmentRfc
