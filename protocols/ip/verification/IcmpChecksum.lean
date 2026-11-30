import FictionetProtoIp
import Ip.Facts.ProtoSpec
import Ipv4Write
import CodecMeaning.Checksum

/-! # The ICMP and ICMPv6 checksums, against RFC 792 and RFC 4443 2.3

`icmp::checksum6` is the Internet checksum of the ICMPv6 pseudo-header of RFC
8200 section 8.1 and the message, so it is zero exactly when the message
verifies (`Icmp6ChecksumVerifies`, `icmp6_checksum`). `icmp::seal6` and
`icmp::seal4` write into the checksum field the value a sender writes,
computed with the field zero (`withChecksum`, the sender's rule of
`Icmp6Encodes` and `Icmp4Encodes`), and leave every other octet as it was
(`icmp6_seal`, `icmp4_seal`).

The pseudo-header sum follows `TcpSegmentRfc`: the four 32-bit words of an
address add up, modulo 65535, to the address, as its eight 16-bit words
do. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip fictionet_codec CodecMeaning FictionetSpec.Ip
open Ipv4Write (wr wr_length wr_wr setSlice_wr u16_to_be_bytes)

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IcmpChecksum

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-! ## Writing two octets -/

theorem put16_spec (bytes : Slice U8) (at' : Usize) (v : U16) (h : at'.val + 2 ≤ bytes.length) :
    icmp.put16 bytes at' v ⦃ b => b.val = wr bytes.val at'.val (Wire.beBytes 2 v.val) ∧
      b.length = bytes.length ⦄ := by
  have hav : bytes.val.length = bytes.length := rfl
  unfold icmp.put16
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  step as ⟨s, back, hs, hsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s (Array.to_slice (core.num.U16.to_be_bytes v))
    (by simp [hsl, hi, Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
  have e : (back s2).val = wr bytes.val at'.val (Wire.beBytes 2 v.val) := by
    rw [hback, hs2, Slice.setSlice!_val]
    simp only [Array.to_slice, Slice.from_val]
    rw [u16_to_be_bytes, setSlice_wr _ _ _ (by simp [Wire.beBytes]; omega)]
  refine ⟨e, ?_⟩
  show (back s2).val.length = bytes.val.length
  rw [e, wr_length _ _ _ (by simp [Wire.beBytes]; omega)]

theorem wr_same (l : List U8) (a : Nat) (w1 w2 : List U8) (hl : w1.length = w2.length)
    (h : a + w1.length ≤ l.length) : wr (wr l a w1) a w2 = wr l a w2 := by
  unfold wr
  have h1 : (l.take a).length = a := by simp; omega
  have e1 : (l.take a ++ w1 ++ l.drop (a + w1.length)).take a = l.take a := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have e2 : (l.take a ++ w1 ++ l.drop (a + w1.length)).drop (a + w2.length) = l.drop (a + w1.length) := by
    rw [← hl, show a + w1.length = (l.take a ++ w1).length by simp [h1]]
    exact List.drop_left
  rw [e1, e2, hl]

theorem wr_append (P l w : List U8) (a : Nat) : P ++ wr l a w = wr (P ++ l) (P.length + a) w := by
  unfold wr
  rw [show P.length + a + w.length = P.length + (a + w.length) by omega]
  simp [List.take_append, List.drop_append, List.take_of_length_le, List.drop_eq_nil_of_le]

theorem wr_get (l w : List U8) (a i : Nat) (hw : a + w.length ≤ l.length) (hi : i < a ∨ a + w.length ≤ i) :
    (wr l a w)[i]? = l[i]? := by
  unfold wr
  have h1 : (l.take a).length = a := by simp; omega
  rcases hi with hi | hi
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take]; simp [hi]
  · rw [List.getElem?_append_right (by simp [h1]; omega), List.getElem?_drop]
    congr 1; simp [h1]; omega

theorem byteAt_wr (l w : List U8) (a i : Nat) (hw : a + w.length ≤ l.length) (hi : i < a ∨ a + w.length ≤ i) :
    byteAt (wire (wr l a w)) i = byteAt (wire l) i := by
  unfold byteAt
  rw [List.getElem?_map, List.getElem?_map, wr_get _ _ _ _ hw hi]

/-! ## The spec's octets as the prelude's -/

theorem toWire_wire (l : List U8) : toWire (wire l) = l := by
  simp [toWire, Function.comp_def]

theorem byte_wire (n : Nat) : UInt8.ofBitVec (Wire.byte n).bv = UInt8.ofNat n := rfl

theorem natBytes_wire (n x : Nat) : natBytes n x = wire (Wire.beBytes n x) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · rw [List.getElem?_map, Wire.beBytes_getElem? _ _ _ hi]
    unfold natBytes
    rw [List.getElem?_map, List.getElem?_range hi]
    simp only [Option.map_some, byte_wire]
    apply congrArg some
    apply UInt8.toNat.inj
    simp [UInt8.toNat_ofNat]
  · rw [List.getElem?_eq_none (by simp [natBytes]; omega), List.getElem?_eq_none (by simp; omega)]

theorem overwrite_wire (l w : List U8) (a : Nat) : overwrite (wire l) a (wire w) = wire (wr l a w) := by
  simp [overwrite, wr]

/-- Two octets written with the checksum of the octets with those two zero:
`withChecksum` leaves the octets as they are. -/
theorem seal_form (m : List U8) (off : Nat) (h : off + 2 ≤ m.length) :
    (wire (wr m off (Wire.beBytes 2 (Wire.internetChecksum (wr m off [0#u8, 0#u8]))))) =
      withChecksum (wire (wr m off (Wire.beBytes 2 (Wire.internetChecksum (wr m off [0#u8, 0#u8]))))) off := by
  have zw : ([0, 0] : Bytes) = wire [0#u8, 0#u8] := rfl
  unfold withChecksum
  simp only
  rw [zw, overwrite_wire, wr_same _ _ _ _ (by simp [Wire.beBytes]) (by simp [Wire.beBytes]; omega),
    toWire_wire, natBytes_wire, overwrite_wire, wr_same _ _ _ _ (by simp [Wire.beBytes]) (by simp; omega)]

/-! ## The pseudo-header -/

/-- The pseudo-header octets `checksum6` sums (RFC 8200 8.1). -/
def pseudo (s d : U128) (len : Nat) : List U8 :=
  Wire.beBytes 16 s.val ++ Wire.beBytes 16 d.val ++ Wire.beBytes 4 len ++ [0#u8, 0#u8, 0#u8, 58#u8]

theorem pseudo_wire (s d : U128) (len : Nat) :
    pseudoHeader6 s.bv d.bv len nhIcmpv6 = wire (pseudo s d len) := by
  unfold pseudoHeader6 pseudo
  simp only [List.map_append, ← natBytes_wire]
  rfl

theorem pseudo_length (s d : U128) (len : Nat) : (pseudo s d len).length = 40 := by
  simp [pseudo]

/-- The words of `2 k` big-endian octets of `n` add up, modulo 65535, to
`n` modulo `65536 ^ k` (from `TcpSegmentRfc`). -/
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
number (from `TcpSegmentRfc`). -/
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

theorem quads_spec (a : U128) :
    icmp.quads a ⦃ v => v.val % 65535 = a.val % 65535 ∧ v.val < 17179869184 ⦄ := by
  unfold icmp.quads
  simp only [lift, bind_ok]
  have ha : a.val < 340282366920938463463374607431768211456 := by scalar_tac
  step as ⟨i, hi, _⟩
  step as ⟨i3, hi3, _⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7, _⟩
  step as ⟨i10, hi10⟩
  step as ⟨v, hv⟩
  simp only [U32.cast_U64_val_eq, UScalar.cast_val_eq, Nat.shiftRight_eq_div_pow] at hi hi3 hi7 hi6 hi10 hv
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

theorem pseudo_words (s d : U128) (len : Nat) :
    (Wire.words16 (pseudo s d len)).sum % 65535 =
      (s.val % 65535 + d.val % 65535 + len % 4294967296 + 58) % 65535 ∧
      58 ≤ (Wire.words16 (pseudo s d len)).sum := by
  have m1 := words16_beBytes_mod 8 s.val
  have m2 := words16_beBytes_mod 8 d.val
  have m3 := words16_beBytes_mod 2 len
  have hs : s.val < 65536 ^ 8 := by
    have : s.val < 340282366920938463463374607431768211456 := by scalar_tac
    norm_num; omega
  have hd : d.val < 65536 ^ 8 := by
    have : d.val < 340282366920938463463374607431768211456 := by scalar_tac
    norm_num; omega
  rw [Nat.mod_eq_of_lt hs] at m1
  rw [Nat.mod_eq_of_lt hd] at m2
  simp only [show 2 * 8 = 16 from rfl, show 2 * 2 = 4 from rfl,
    show (65536 : Nat) ^ 2 = 4294967296 from rfl] at m1 m2 m3
  have hw : (Wire.words16 (pseudo s d len)).sum = (Wire.words16 (Wire.beBytes 16 s.val)).sum +
      (Wire.words16 (Wire.beBytes 16 d.val)).sum + (Wire.words16 (Wire.beBytes 4 len)).sum + 58 := by
    simp only [pseudo]
    rw [Wire.words16_sum_append _ _ (by simp [Wire.beBytes]), Wire.words16_sum_append _ _ (by simp [Wire.beBytes]),
      Wire.words16_sum_append _ _ (by simp [Wire.beBytes])]
    simp [Wire.words16]
  constructor <;> omega

/-! ## The ICMPv6 checksum -/

theorem beBytes4_mod (n : Nat) : Wire.beBytes 4 (n % 4294967296) = Wire.beBytes 4 n := by
  simp only [Wire.beBytes]
  refine congrArg₂ List.cons (UScalar.eq_of_val_eq (by simp [Wire.byte_val]; omega))
    (congrArg₂ List.cons (UScalar.eq_of_val_eq (by simp [Wire.byte_val]; omega))
      (congrArg₂ List.cons (UScalar.eq_of_val_eq (by simp [Wire.byte_val]; omega))
        (congrArg₂ List.cons (UScalar.eq_of_val_eq (by simp [Wire.byte_val])) rfl)))

theorem pseudo_mod (s d : U128) (n : Nat) : pseudo s d (n % 4294967296) = pseudo s d n := by
  unfold pseudo
  rw [beBytes4_mod]

/-- `pseudo6` initializes the Internet checksum state with the RFC 8200 8.1 /
RFC 4443 2.3 pseudo-header. -/
theorem pseudo6_spec (s d : U128) (len : U32) :
    icmp.pseudo6 s d len ⦃ st => Holds st (pseudo s d len.val) ⦄ := by
  unfold icmp.pseudo6
  simp only [lift, bind_ok]
  step with quads_spec s as ⟨qs, hqs1, hqs2⟩
  step with quads_spec d as ⟨qd, hqd1, hqd2⟩
  step as ⟨i2, hi2⟩
  have hl : (UScalar.cast UScalarTy.U64 len).val = len.val := U32.cast_U64_val_eq len
  have k58 : (UScalar.cast UScalarTy.U64 icmp.ICMPV6).val = 58 := by
    unfold icmp.ICMPV6; simp
  step as ⟨i4, hi4⟩
  step as ⟨t, ht⟩
  rw [hl] at hi4
  rw [k58] at ht
  obtain ⟨pw, p58⟩ := pseudo_words s d len.val
  have hlen_lt : len.val < 4294967296 := by scalar_tac
  have hfold : Wire.foldCarries t.val = Wire.foldCarries (Wire.words16 (pseudo s d len.val)).sum := by
    apply foldCarries_congr
    · rw [pw, Nat.mod_eq_of_lt hlen_lt, ht, hi4, hi2]; omega
    · omega
  exact holds_of_total t (pseudo s d len.val) (by rw [pseudo_length]) hfold

/-- `checksum6` is the Internet checksum of the pseudo-header and the
message. -/
theorem checksum6_spec (s d : U128) (m : Slice U8) :
    icmp.checksum6 s d m ⦃ v => v.val = Wire.internetChecksum (pseudo s d m.length ++ m.val) ⦄ := by
  have hav : m.val.length = m.length := rfl
  unfold icmp.checksum6
  simp only [lift, bind_ok]
  have hl : (UScalar.cast UScalarTy.U32 (Slice.len m)).val = m.length % 4294967296 := by
    rw [UScalar.cast_val_eq]; simp
  apply WP.spec_bind (pseudo6_spec s d (UScalar.cast UScalarTy.U32 (Slice.len m)))
  intro st hst
  rw [hl, pseudo_mod] at hst
  apply WP.spec_bind (run_spec st m)
  intro r hr
  obtain ⟨n, st2⟩ := r
  obtain ⟨-, hr2⟩ := hr
  simp only at hr2 ⊢
  rw [hr2]
  exact value_holds _ _ (holds_foldl m.val st _ hst)

/-- **Receiving ICMPv6.** `icmp::checksum6` over a message as received is
zero exactly when its checksum verifies over the pseudo-header of RFC 8200
section 8.1 with Next Header 58 (RFC 4443 2.3, `Icmp6ChecksumVerifies`). -/
theorem icmp6_checksum (s d : U128) (m : Slice U8) :
    icmp.checksum6 s d m ⦃ v => (v.val = 0 ↔ Icmp6ChecksumVerifies s.bv d.bv (wire m.val)) ⦄ := by
  apply WP.spec_mono (checksum6_spec s d m)
  intro v hv
  unfold Icmp6ChecksumVerifies ChecksumVerifies
  rw [List.length_map, show m.val.length = m.length from rfl, pseudo_wire, ← List.map_append, toWire_wire,
    hv, Wire.internetChecksum]
  have := Wire.foldCarries_lt (Wire.words16 (pseudo s d m.length ++ m.val)).sum
  unfold Wire.onesSum
  omega

/-- **Sending ICMPv6.** `icmp::seal6` writes into the checksum field of a
message of at least four octets the value an originator writes, computed
over the pseudo-header and the message with the field zero (RFC 4443 2.3,
the checksum rule of `Icmp6Encodes`), leaving every other octet; a shorter
message, with no checksum field, it leaves alone. -/
theorem icmp6_seal (s d : U128) (m : Slice U8) :
    icmp.seal6 s d m ⦃ r =>
      r.2.length = m.length ∧
      (m.length < 4 → r.1 = false ∧ r.2 = m) ∧
      (4 ≤ m.length → r.1 = true ∧
        pseudoHeader6 s.bv d.bv (wire r.2.val).length nhIcmpv6 ++ (wire r.2.val) =
          withChecksum (pseudoHeader6 s.bv d.bv (wire r.2.val).length nhIcmpv6 ++ (wire r.2.val)) 42 ∧
        ∀ i, i ≠ 2 → i ≠ 3 → byteAt (wire r.2.val) i = byteAt (wire m.val) i) ⦄ := by
  have hav : m.val.length = m.length := rfl
  unfold icmp.seal6
  simp only []
  split
  · rename_i h
    have : m.length < 4 := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨by simp, fun _ => by simp, fun h4 => absurd h4 (by omega)⟩
  rename_i h
  have h4 : 4 ≤ m.length := by scalar_tac
  step with put16_spec m 2#usize 0#u16 (by simp only [show (2#usize : Usize).val = 2 from rfl]; omega)
    as ⟨m1, v1, l1⟩
  step with checksum6_spec s d m1 as ⟨c, hc⟩
  step with put16_spec m1 2#usize c (by simp only [show (2#usize : Usize).val = 2 from rfl]; omega)
    as ⟨m2, v2, l2⟩
  have z2 : Wire.beBytes 2 0 = [0#u8, 0#u8] := rfl
  rw [z2] at v1
  rw [v1, wr_same _ _ _ _ (by simp [Wire.beBytes]) (by simp; omega)] at v2
  rw [l1] at hc
  refine ⟨by rw [l2, l1], fun h' => absurd h4 (by omega), fun _ => ⟨?_, ?_⟩⟩
  · have lm2 : (wire m2.val).length = m.length := by
      rw [List.length_map]; exact (l2.trans l1)
    rw [lm2, pseudo_wire, ← List.map_append, v2, hc, v1, wr_append, wr_append, pseudo_length]
    exact seal_form _ 42 (by rw [List.length_append, pseudo_length]; omega)
  · intro i h2 h3
    rw [v2]
    exact byteAt_wr _ _ _ _ (by simp [Wire.beBytes]; omega) (by simp [Wire.beBytes]; omega)

/-- **Sending ICMP.** `icmp::seal4` writes into the checksum field of a
message of at least four octets the value a sender writes, computed over the
message with the field zero (RFC 792, the checksum rule of `Icmp4Encodes`),
leaving every other octet; a shorter message it leaves alone. -/
theorem icmp4_seal (m : Slice U8) :
    icmp.seal4 m ⦃ r =>
      r.2.length = m.length ∧
      (m.length < 4 → r.1 = false ∧ r.2 = m) ∧
      (4 ≤ m.length → r.1 = true ∧ (wire r.2.val) = withChecksum (wire r.2.val) 2 ∧
        ∀ i, i ≠ 2 → i ≠ 3 → byteAt (wire r.2.val) i = byteAt (wire m.val) i) ⦄ := by
  have hav : m.val.length = m.length := rfl
  unfold icmp.seal4
  simp only []
  split
  · rename_i h
    have : m.length < 4 := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨by simp, fun _ => by simp, fun h4 => absurd h4 (by omega)⟩
  rename_i h
  have h4 : 4 ≤ m.length := by scalar_tac
  step with put16_spec m 2#usize 0#u16 (by simp only [show (2#usize : Usize).val = 2 from rfl]; omega)
    as ⟨m1, v1, l1⟩
  step with internet_spec m1 as ⟨c, hc⟩
  step with put16_spec m1 2#usize c (by simp only [show (2#usize : Usize).val = 2 from rfl]; omega)
    as ⟨m2, v2, l2⟩
  have z2 : Wire.beBytes 2 0 = [0#u8, 0#u8] := rfl
  rw [z2] at v1
  rw [v1, wr_same _ _ _ _ (by simp [Wire.beBytes]) (by simp; omega)] at v2
  refine ⟨by rw [l2, l1], fun h' => absurd h4 (by omega), fun _ => ⟨?_, ?_⟩⟩
  · rw [v2, hc, v1]
    exact seal_form _ 2 (by omega)
  · intro i h2 h3
    rw [v2]
    exact byteAt_wr _ _ _ _ (by simp [Wire.beBytes]; omega) (by simp [Wire.beBytes]; omega)

end IcmpChecksum
