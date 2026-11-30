import FictionetProtoIp
import IpCodecWire
import Ip.Facts.ProtoSpec
import Ip.Facts.Receive4
import Ipv4Decode
import Ipv4Write

/-! # The quoted header, the ECN codepoint and the reassembled header

`ipv4_quoted`: `ipv4::quoted` names the protocol of the header an ICMP error
quotes exactly as `rfc/ip`'s `quotedProtocol` does (RFC 1122 3.2.2), and
gives the header's length, when the whole header is there.

`ipv4_ecn`: `ipv4::ecn` is the two low bits of the Type of Service octet, the
ECN field (RFC 3168 5). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip FictionetSpec.Ip.Witness

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Ipv4Rejoin

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

theorem header_min : ipv4.HEADER_MIN = 20#usize := by unfold ipv4.HEADER_MIN; rfl

/-- RFC 1122 3.2.2: the quoted header names the protocol (`quotedProtocol`),
and `ipv4::quoted` gives it, with the header's length, exactly when the
whole header is in the quote. -/
theorem ipv4_quoted (q : Slice U8) :
    ipv4.quoted q ⦃ r =>
      match r with
      | some x =>
        quotedProtocol (wire q.val) = some x.protocol.val ∧
          x.header_len.val = v4HeaderLen (wire q.val) ∧ v4HeaderLen (wire q.val) ≤ q.length
      | none => quotedProtocol (wire q.val) = none ∨ q.length < v4HeaderLen (wire q.val) ⦄ := by
  have hB : (wire q.val).length = q.length := by simp [Slice.length]
  unfold ipv4.quoted
  dsimp only
  rw [header_min]
  split
  · rename_i h
    simp only [WP.spec_ok]
    left
    unfold quotedProtocol
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hB]; scalar_tac))]
  rename_i h20
  step as ⟨first, hfirst⟩
  have b0 : byteAt (wire q.val) 0 = first.val := by
    rw [Ipv4Decode.byteAt_w _ _ (by scalar_tac), hfirst]
    try simp [getElem!_pos q.val 0 (by scalar_tac)]
  step as ⟨v, hv, _⟩
  have hver : v4Version (wire q.val) = v.val := by
    rw [v4Version, b0, hv, Nat.shiftRight_eq_div_pow]
  split
  · rename_i hne
    simp only [WP.spec_ok]
    left
    unfold quotedProtocol
    refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
    rw [hver]
    intro ⟨_, e, _⟩
    apply (bne_iff_ne).mp hne; exact UScalar.eq_of_val_eq (by rw [e]; rfl)
  rename_i heq
  have ver4 : v4Version (wire q.val) = 4 := by
    rw [hver]
    have := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr heq)
    rw [this]; rfl
  step as ⟨low, hlow⟩
  step as ⟨wide, hwide⟩
  step as ⟨hl, hhl⟩
  have hihl : v4Ihl (wire q.val) = first.val % 16 := by rw [v4Ihl, b0]
  have hhlv : hl.val = v4HeaderLen (wire q.val) := by
    rw [hhl, hwide, U8.cast_Usize_val_eq, hlow, UScalar.val_and, v4HeaderLen, hihl]
    rw [show (15#u8 : U8).val = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  split
  · rename_i hlt
    simp only [WP.spec_ok]
    left
    unfold quotedProtocol
    refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
    intro ⟨_, _, h5⟩
    have : hl.val < 20 := by scalar_tac
    rw [hhlv, v4HeaderLen] at this
    omega
  rename_i hge
  have h5 : v4Ihl (wire q.val) ≥ 5 := by
    have : 20 ≤ hl.val := by scalar_tac
    rw [hhlv, v4HeaderLen] at this
    omega
  have qp : quotedProtocol (wire q.val) = some (v4Protocol (wire q.val)) := by
    unfold quotedProtocol
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by rw [hB]; scalar_tac, ver4, h5⟩)]
  split
  · rename_i hcut
    simp only [WP.spec_ok]
    right
    rw [← hhlv]; scalar_tac
  rename_i hin
  step as ⟨pr, hpr⟩
  refine ⟨?_, hhlv, by rw [← hhlv]; scalar_tac⟩
  rw [qp, v4Protocol, Ipv4Decode.byteAt_w _ _ (by scalar_tac), hpr]
  try simp [getElem!_pos q.val 9 (by scalar_tac)]

/-- RFC 3168 5: the ECN field is the two low bits of the Type of Service
octet. -/
theorem ipv4_ecn (p : Slice U8) (h : 2 ≤ p.length) :
    ipv4.ecn p ⦃ c => c.val = v4Tos (wire p.val) % 4 ⦄ := by
  unfold ipv4.ecn
  step as ⟨b, hb⟩
  simp only [WP.spec_ok, UScalar.val_and]
  rw [show (3#u8 : U8).val = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, v4Tos,
    Ipv4Decode.byteAt_w _ _ (by scalar_tac), hb]
  try simp [getElem!_pos p.val 1 (by scalar_tac)]

/-! ## The reassembled header -/

theorem header_max : ipv4.HEADER_MAX = 60#usize := by unfold ipv4.HEADER_MAX; rfl
theorem total_max : ipv4.TOTAL_MAX = 65535#usize := by unfold ipv4.TOTAL_MAX; rfl

/-- The Type of Service octet with its two low bits replaced. -/
theorem tos_bits (a e : Nat) (ha : a < 256) :
    (a &&& 252) ||| (e &&& 3) = a / 4 * 4 + e % 4 := by
  rw [show (3 : Nat) = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  have k : a &&& 252 = a / 4 * 4 := by interval_cases a <;> rfl
  rw [k]
  exact Ipv4Decode.lor_eq_add _ _ 2 (by omega) (Nat.mod_lt _ (by norm_num))

/-- Reserved and Don't Fragment flags of the flags word (`& 0xc000`). -/
theorem df_bits (f : U16) (x6 x7 : Nat) (h6 : x6 < 256) (h7 : x7 < 256) (hf : f.val = x6 * 256 + x7) :
    (f &&& 49152#u16).val = x6 / 64 * 64 * 256 := by
  rw [UScalar.val_and, show (49152#u16 : U16).val = 49152 by rfl, hf]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases h14 : k < 14
  · have h0 : (49152 : Nat).testBit k = false := by interval_cases k <;> decide
    have h1 : (x6 / 64 * 64 * 256).testBit k = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, show x6 / 64 * 64 * 256 = (x6 / 64) * 2 ^ 14 by rw [Nat.mul_assoc]; rfl]
      have hdiv : 2 ^ 14 = 2 ^ k * (2 * 2 ^ (13 - k)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      have hmod : (x6 / 64) * 2 ^ 14 / 2 ^ k % 2 = 0 := by
        rw [hdiv, Nat.mul_comm (x6 / 64), Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k),
          Nat.mul_assoc, Nat.mul_mod_right]
      rw [hmod]; rfl
    simp [h0, h1]
  · by_cases h16 : k < 16
    · interval_cases k
      · simp only [show (49152 : Nat).testBit 14 = true by decide, Bool.and_true]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have h14e : (x6 * 256 + x7) / 2 ^ 14 % 2 = x6 / 64 * 64 * 256 / 2 ^ 14 % 2 := by omega
        rw [h14e]
      · simp only [show (49152 : Nat).testBit 15 = true by decide, Bool.and_true]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have h15e : (x6 * 256 + x7) / 2 ^ 15 % 2 = x6 / 64 * 64 * 256 / 2 ^ 15 % 2 := by omega
        rw [h15e]
    · have h0 : (49152 : Nat).testBit k = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : 49152 < 2 ^ k :=
          Nat.lt_of_lt_of_le (by decide : 49152 < 2 ^ 16) (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.div_eq_of_lt this]; rfl
      have h1 : (x6 / 64 * 64 * 256).testBit k = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : x6 / 64 * 64 * 256 < 2 ^ k :=
          Nat.lt_of_lt_of_le (by omega : x6 / 64 * 64 * 256 < 2 ^ 16) (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.div_eq_of_lt this]; rfl
      simp [h0, h1]

/-- `ipv4::rejoin` on a header it takes: the octets it leaves. -/
theorem rejoin_true (unit : Slice U8) (hl : Usize) (ecn : U8) (h20 : 20 ≤ hl.val)
    (h60 : hl.val ≤ 60) (hin : hl.val ≤ unit.length) (hmax : unit.length ≤ 65535)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : U8) (rest : List U8)
    (hu : unit.val = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] ++ rest) :
    ipv4.rejoin unit hl ecn ⦃ r => r.1 = true ∧ r.2.length = unit.length ∧
      ∃ (t T1 T0 F1 F0 S1 S0 : U8),
        r.2.val = [a0, t, T1, T0, a4, a5, F1, F0, a8, a9, S1, S0] ++ rest ∧
        t.val = a1.val / 4 * 4 + ecn.val % 4 ∧ T1.val * 256 + T0.val = unit.length ∧
        F1.val * 256 + F0.val = a6.val / 64 * 64 * 256 ∧
        S1.val * 256 + S0.val = Wire.internetChecksum
          (([a0, t, T1, T0, a4, a5, F1, F0, a8, a9, 0#u8, 0#u8] ++ rest).take hl.val) ⦄ := by
  have hav : unit.val.length = unit.length := rfl
  have hrl : rest.length + 12 = unit.length := by rw [← hav, hu]; simp
  unfold ipv4.rejoin
  rw [header_min, header_max, total_max]
  have c1 : ¬ hl < 20#usize := by scalar_tac
  have c2 : ¬ hl > 60#usize := by scalar_tac
  have c3 : ¬ Slice.len unit < hl := by scalar_tac
  have c4 : ¬ Slice.len unit > 65535#usize := by scalar_tac
  simp only [c1, c2, c3, c4, ↓reduceIte]
  step as ⟨total, htotal⟩
  have tv : total.val = unit.length := by
    rw [htotal, UScalar.cast_val_eq, Slice.len_val]; simp; omega
  step with Ipv4Decode.be16_spec unit 6#usize (by scalar_tac) as ⟨i3, hi3⟩
  step as ⟨flags, hflags⟩
  have hb6 : byteAt (wire unit.val) 6 = a6.val := by rw [hu]; simp [byteAt]
  have hb7 : byteAt (wire unit.val) 7 = a7.val := by rw [hu]; simp [byteAt]
  have fv : flags.val = a6.val / 64 * 64 * 256 := by
    rw [hflags]
    apply df_bits _ _ _ (Ipv4Decode.bits_lt a6) (Ipv4Decode.bits_lt a7)
    rw [hi3, Ipv4Decode.be16_eq, hb6, hb7]
  step as ⟨i4, hi4⟩
  have e4 : i4 = a1 := by
    have h1 : unit.val[1]? = some a1 := by rw [hu]; rfl
    rw [hi4]
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans h1)
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  have tvv : i7.val = a1.val / 4 * 4 + ecn.val % 4 := by
    rw [hi7, UScalar.val_or, hi5, hi6, UScalar.val_and, UScalar.val_and, e4]
    exact tos_bits _ _ (Ipv4Decode.bits_lt a1)
  step as ⟨u1, hu1⟩
  have v1 : u1.val = [a0, i7, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] ++ rest := by
    rw [hu1, Slice.set_val_eq]; simp [hu]
  step with Ipv4Write.put16_spec u1 2#usize total (by scalar_tac) as ⟨u2, v2, l2⟩
  rw [v1, Ipv4Write.be2_eq] at v2
  simp [Ipv4Write.wr] at v2
  step with Ipv4Write.put16_spec u2 6#usize flags (by scalar_tac) as ⟨u3, v3, l3⟩
  rw [v2, Ipv4Write.be2_eq] at v3
  simp [Ipv4Write.wr] at v3
  step with Ipv4Write.put16_spec u3 10#usize 0#u16 (by scalar_tac) as ⟨u4, v4, l4⟩
  rw [v3, Ipv4Write.be2_eq, Ipv4Write.byte_zero] at v4
  simp [Ipv4Write.wr, Ipv4Write.byte_zero] at v4
  step as ⟨hdr, hhdr, hhdrlen⟩
  step with CodecMeaning.internet_spec as ⟨sum, hsum⟩
  step with Ipv4Write.put16_spec u4 10#usize sum (by scalar_tac) as ⟨u5, v5, l5⟩
  rw [v4, Ipv4Write.be2_eq] at v5
  simp [Ipv4Write.wr] at v5
  refine ⟨by rw [l5, l4, l3, l2]; show u1.val.length = unit.val.length; rw [v1, hu]; simp, i7,
    Wire.byte (total.val / 256), Wire.byte total.val, Wire.byte (flags.val / 256),
    Wire.byte flags.val, Wire.byte (sum.val / 256), Wire.byte sum.val, ?_, tvv, ?_, ?_, ?_⟩
  · rw [v5]; rfl
  · rw [Ipv4Write.be2_val _ (Ipv4Write.u16_lt _), tv]
  · rw [Ipv4Write.be2_val _ (Ipv4Write.u16_lt _), fv]
  · rw [Ipv4Write.be2_val _ (Ipv4Write.u16_lt _), hsum, hhdr, v4]
    simp [List.slice]

/-- Twelve octets and the rest. -/
theorem split12 (l : List U8) (h : 12 ≤ l.length) :
    ∃ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : U8) (rest : List U8),
      l = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] ++ rest := by
  match l, h with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: rest, _ =>
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, rest, rfl⟩
  | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h
  | [_, _, _, _, _, _], h | [_, _, _, _, _, _, _], h | [_, _, _, _, _, _, _, _], h
  | [_, _, _, _, _, _, _, _, _], h | [_, _, _, _, _, _, _, _, _, _], h
  | [_, _, _, _, _, _, _, _, _, _, _], h => simp at h

/-- An octet past a twelve-octet prefix. -/
theorem byteAt_past (P rest : List U8) (hP : P.length = 12) (i : Nat) (hi : 12 ≤ i) :
    byteAt (wire (P ++ rest)) i = byteAt (wire rest) (i - 12) := by
  simp only [byteAt, List.map_append]
  rw [List.getElem?_append_right (by simp [hP]; omega)]
  simp [hP]

/-- An octet inside the first `n`. -/
theorem byteAt_take (b : Bytes) (n i : Nat) (h : i < n) : byteAt (b.take n) i = byteAt b i := by
  simp [byteAt, List.getElem?_take, h]

/-- A slice inside the first `n`. -/
theorem slice_take (b : Bytes) (n a k : Nat) (h : a + k ≤ n) : slice (b.take n) a k = slice b a k := by
  unfold slice
  rw [List.drop_take, List.take_take]
  congr 1; omega

theorem u8_lt (x : U8) : x.val < 256 := Ipv4Decode.bits_lt x

/-- An octet of a prefix. -/
theorem byteAt_pre (P rest : List U8) (k : Nat) (hk : k < P.length) :
    byteAt (wire (P ++ rest)) k = (P[k]'hk).val := by
  rw [Ipv4Decode.byteAt_w _ _ (by simp; omega), getElem!_pos _ k (by simp; omega),
    List.getElem_append_left hk]

/-- RFC 791 3.2's reassembled header, as `ipv4::rejoin` writes it in front of
the whole data: it takes a header of 20 to 60 octets within octets that Total
Length can count, and then Total Length is the octets, the reserved flag and
Don't Fragment are kept, More Fragments and Fragment Offset are zero, the ECN
field (RFC 3168 5) is `ecn`'s two low bits under the DSCP kept, the header
checksum verifies (RFC 1122 3.2.1.2), and every other octet is as it was.
Otherwise it writes nothing. -/
theorem ipv4_rejoin (unit : Slice U8) (hl : Usize) (ecn : U8) :
    ipv4.rejoin unit hl ecn ⦃ r =>
      (r.1 = true ↔
        (20 ≤ hl.val ∧ hl.val ≤ 60 ∧ hl.val ≤ unit.length ∧ unit.length ≤ 65535)) ∧
      (r.1 = false → r.2 = unit) ∧
      (r.1 = true →
        (wire r.2.val).length = (wire unit.val).length ∧
        v4TotalLength (wire r.2.val) = (wire unit.val).length ∧
        v4Tos (wire r.2.val) = v4Tos (wire unit.val) / 4 * 4 + ecn.val % 4 ∧
        v4DF (wire r.2.val) = v4DF (wire unit.val) ∧
        v4ReservedFlag (wire r.2.val) = v4ReservedFlag (wire unit.val) ∧ v4MF (wire r.2.val) = false ∧
        v4FragmentOffset (wire r.2.val) = 0 ∧
        ChecksumVerifies ((wire r.2.val).take hl.val) ∧
        ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 6 → i ≠ 7 → i ≠ 10 → i ≠ 11 →
          byteAt (wire r.2.val) i = byteAt (wire unit.val) i) ⦄ := by
  have hav : unit.val.length = unit.length := rfl
  by_cases hc : 20 ≤ hl.val ∧ hl.val ≤ 60 ∧ hl.val ≤ unit.length ∧ unit.length ≤ 65535
  · obtain ⟨h20, h60, hin, hmax⟩ := hc
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, rest, hu⟩ :=
      split12 unit.val (by rw [hav]; omega)
    apply WP.spec_mono (rejoin_true unit hl ecn h20 h60 hin hmax
      a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 rest hu)
    rintro ⟨b, u'⟩ ⟨hb, hlen, t, T1, T0, F1, F0, S1, S0, hv, ht, hT, hF, hS⟩
    simp only at hb hlen hv ⊢
    subst hb
    have hrl : rest.length + 12 = unit.length := by rw [← hav, hu]; simp
    have f6 : F0.val = 0 ∧ F1.val = a6.val / 64 * 64 := by
      have := u8_lt F0; have := u8_lt F1; have := u8_lt a6; omega
    refine ⟨by simp; exact ⟨h20, h60, hin, hmax⟩, by simp, fun _ => ?_⟩
    rw [hv, hu]
    have pre : ∀ (P : List U8) (k : Nat) (hk : k < P.length), byteAt (wire (P ++ rest)) k =
        (P[k]'hk).val := fun P k hk => byteAt_pre P rest k hk
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [v4TotalLength, Ipv4Decode.be16_eq, pre _ 2 (by simp), pre _ 3 (by simp)]
      show T1.val * 256 + T0.val = _
      rw [hT]
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
      clear hv hu pre hS
      omega
    · rw [v4Tos, v4Tos, pre _ 1 (by simp), pre _ 1 (by simp)]; exact ht
    · rw [v4DF, v4DF, pre _ 6 (by simp), pre _ 6 (by simp)]
      show decide ((F1.val / 64) % 2 = 1) = decide ((a6.val / 64) % 2 = 1)
      rw [f6.2, show a6.val / 64 * 64 / 64 = a6.val / 64 by omega]
    · rw [v4ReservedFlag, v4ReservedFlag, pre _ 6 (by simp), pre _ 6 (by simp)]
      show decide ((F1.val / 128) % 2 = 1) = decide ((a6.val / 128) % 2 = 1)
      rw [f6.2, show a6.val / 64 * 64 / 128 = a6.val / 128 by omega]
    · rw [v4MF, pre _ 6 (by simp)]
      show decide ((F1.val / 32) % 2 = 1) = false
      rw [f6.2]; simp; omega
    · rw [v4FragmentOffset, Ipv4Decode.be16_eq, pre _ 6 (by simp), pre _ 7 (by simp)]
      show (F1.val * 256 + F0.val) % 8192 = 0
      rw [f6.1, f6.2]; omega
    · rw [ChecksumVerifies, ← List.map_take, Ipv4Encode.toWire_wire]
      have e : ([a0, t, T1, T0, a4, a5, F1, F0, a8, a9, S1, S0] ++ rest).take hl.val =
          [a0, t, T1, T0, a4, a5, F1, F0, a8, a9] ++ [S1, S0] ++ rest.take (hl.val - 12) := by
        rw [List.take_append, List.take_of_length_le (by simp; omega)]; simp
      have e0 : ([a0, t, T1, T0, a4, a5, F1, F0, a8, a9, 0#u8, 0#u8] ++ rest).take hl.val =
          [a0, t, T1, T0, a4, a5, F1, F0, a8, a9] ++ [0#u8, 0#u8] ++ rest.take (hl.val - 12) := by
        rw [List.take_append, List.take_of_length_le (by simp; omega)]; simp
      rw [e]
      exact Ipv4Encode.cv_written _ _ (by simp) S1 S0 (by rw [hS, e0])
    · intro i n1 n2 n3 n6 n7 n10 n11
      by_cases hi : i < 12
      · rw [pre _ i (by simp; omega), pre _ i (by simp; omega)]
        interval_cases i <;> first | (exfalso; contradiction) | rfl
      · rw [byteAt_past _ _ (by simp) _ (by omega), byteAt_past _ _ (by simp) _ (by omega)]
  · unfold ipv4.rejoin
    rw [header_min, header_max, total_max]
    try dsimp only
    split
    · simp only [WP.spec_ok]; refine ⟨?_, by simp, by simp⟩; simp; scalar_tac
    split
    · simp only [WP.spec_ok]; refine ⟨?_, by simp, by simp⟩; simp; scalar_tac
    split
    · simp only [WP.spec_ok]; refine ⟨?_, by simp, by simp⟩; simp; scalar_tac
    split
    · simp only [WP.spec_ok]; refine ⟨?_, by simp, by simp⟩; simp; scalar_tac
    exfalso; apply hc; refine ⟨?_, ?_, ?_, ?_⟩ <;> scalar_tac

end Ipv4Rejoin
