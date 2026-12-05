import Asn1Proofs.Effect.Base
import Asn1Proofs.Effect.Encode
import Asn1Proofs.Lemmas.Codec
import Asn1Proofs.Lemmas.Header
import Asn1.Spec.Header
import Asn1.Facts.ProtoSpec

/-!
# The translated DER header writer meets X.690

`Header::emitter(Der)` for any definite length and any tag number builds
exactly `Asn1Spec.identifierOctets` followed by
`Asn1Spec.lengthOctets` (X.690 8.1.2.2, 8.1.3, 10.1): `header_encode_rfc`.
-/

open Aeneas Aeneas.Std Result fictionet_proto_asn1 fictionet_codec Asn1Proofs.Effect

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Asn1Encode

theorem tagClass_ofBits (c : asn1.Class) :
    Asn1Codec.tagClass c =
      Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant c).val.toNat := by
  rw [class_disc_val c]
  cases c <;> rfl

theorem beDigits_succ : ∀ (r n : Nat), beDigits n (r + 1) = beDigits (n / 256) r ++ [n % 256] := by
  intro r
  induction r with
  | zero => intro n; simp [beDigits]
  | succ r ih =>
    intro n
    have h : n / 256 ^ (r + 1) = n / 256 / 256 ^ r := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    show n / 256 ^ (r + 1) % 256 :: beDigits n (r + 1) =
      (n / 256 / 256 ^ r % 256 :: beDigits (n / 256) r) ++ [n % 256]
    rw [ih, h]
    rfl

theorem base256_eq_beDigits (n : Nat) :
    Asn1Spec.base256 n = beDigits n (Asn1Spec.base256 n).length := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 256
    · rw [Asn1Spec.base256_length_one _ h]
      simp [beDigits, Nat.mod_eq_of_lt h]
    · have hb : Asn1Spec.base256 n = Asn1Spec.base256 (n / 256) ++ [n % 256] := by
        rw [Asn1Spec.base256]; simp [h]
      have ih' := ih (n / 256) (by omega)
      rw [hb, List.length_append, List.length_singleton, beDigits_succ, ← ih']

theorem base256_split (n : Nat) (h : ¬ n < 256) :
    Asn1Spec.base256 n = Asn1Spec.base256 (n / 256) ++ [n % 256] := by
  rw [Asn1Spec.base256]; simp [h]

/-- A number from `256 ^ (L - 1)` to below `256 ^ L` has `L` base-256 digits. -/
theorem base256_length_of : ∀ (L n : Nat), 1 ≤ L → 256 ^ (L - 1) ≤ n → n < 256 ^ L →
    (Asn1Spec.base256 n).length = L := by
  intro L
  induction L with
  | zero => intro n h; omega
  | succ L ih =>
    intro n _ hlo hhi
    by_cases hL : L = 0
    · subst hL; simp at hhi; rw [Asn1Spec.base256_length_one _ hhi]; rfl
    · simp only [Nat.add_sub_cancel] at hlo
      have h256 : 256 ≤ 256 ^ L := by
        calc 256 = 256 ^ 1 := rfl
          _ ≤ 256 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
      rw [base256_split n (by omega), List.length_append, List.length_singleton]
      have hpow : 256 ^ (L - 1) * 256 = 256 ^ L := by rw [← pow_succ]; congr 1; omega
      rw [ih (n / 256) (by omega) ?_ ?_]
      · rw [Nat.le_div_iff_mul_le (by decide), hpow]; exact hlo
      · rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]; exact hhi

/-- A number below `256 ^ k` has at most `k` base-256 digits. -/
theorem base256_len_le : ∀ (k n : Nat), 1 ≤ k → n < 256 ^ k → (Asn1Spec.base256 n).length ≤ k := by
  intro k
  induction k with
  | zero => intro n h; omega
  | succ k ih =>
    intro n _ hn
    by_cases h : n < 256
    · rw [Asn1Spec.base256_length_one _ h]; simp
    · have hk : k ≠ 0 := by intro hk; subst hk; simp at hn; omega
      rw [base256_split n h, List.length_append, List.length_singleton]
      have := ih (n / 256) (by omega) (by rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]; exact hn)
      omega

/-- `usize` is 32 or 64 bits wide. -/
theorem usize_bits : UScalarTy.Usize.numBits = 32 ∨ UScalarTy.Usize.numBits = 64 := by
  simp only [UScalarTy.numBits]
  exact System.Platform.numBits_eq

/-- A `usize` has at most eight base-256 digits. -/
theorem usize_base256_len (n : Usize) : (Asn1Spec.base256 n.val).length ≤ 8 := by
  have hlt : n.val < 2 ^ UScalarTy.Usize.numBits := n.bv.isLt
  have hle : 2 ^ UScalarTy.Usize.numBits ≤ 256 ^ 8 := by
    rcases usize_bits with h | h <;> rw [h] <;> norm_num
  exact base256_len_le 8 n.val (by decide) (by omega)

theorem base256_len_log (n : Nat) (hlo : 128 ≤ n) :
    (Asn1Spec.base256 n).length = (Nat.log 2 n + 1 + 7) / 8 := by
  have hLlo : 7 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have h256 : ∀ x, (256 : Nat) ^ x = 2 ^ (8 * x) := fun x => by
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← pow_mul]
  have hge : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hsucc : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) _
  apply base256_length_of ((Nat.log 2 n + 1 + 7) / 8) n (by omega)
  · rw [h256]; exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hge
  · rw [h256]; exact lt_of_lt_of_le hsucc (Nat.pow_le_pow_right (by decide) (by omega))

theorem lengthOctets_toNat (n : Nat) (hn : (Asn1Spec.base256 n).length ≤ 127) :
    (Asn1Spec.lengthOctets n).map UInt8.toNat =
      if n ≤ 127 then [n] else (128 + (Asn1Spec.base256 n).length) :: Asn1Spec.base256 n := by
  unfold Asn1Spec.lengthOctets
  split
  · simp [Asn1Spec.uint8_ofNat_toNat_of_lt n (by omega)]
  · simp only [List.map_cons, List.map_map]
    rw [Asn1Spec.uint8_ofNat_toNat_of_lt _ (by omega)]
    congr 1
    conv => rhs; rw [← List.map_id (Asn1Spec.base256 n)]
    apply List.map_congr_left
    intro d hd
    exact Asn1Spec.uint8_ofNat_toNat_of_lt d (Asn1Spec.base256_lt n d hd)

/-! ## The tag number in base 128 -/

/-- The last `r` base-128 digits of `n`, most significant first. -/
def b7Digits (n : Nat) : Nat → List Nat
  | 0 => []
  | r + 1 => n / 128 ^ r % 128 :: b7Digits n r

theorem b7Digits_succ : ∀ (r n : Nat), b7Digits n (r + 1) = b7Digits (n / 128) r ++ [n % 128] := by
  intro r
  induction r with
  | zero => intro n; simp [b7Digits]
  | succ r ih =>
    intro n
    have h : n / 128 ^ (r + 1) = n / 128 / 128 ^ r := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    show n / 128 ^ (r + 1) % 128 :: b7Digits n (r + 1) =
      (n / 128 / 128 ^ r % 128 :: b7Digits (n / 128) r) ++ [n % 128]
    rw [ih, h]
    rfl

theorem base128_split (n : Nat) (h : ¬ n < 128) :
    Asn1Spec.base128 n = Asn1Spec.base128 (n / 128) ++ [n % 128] := by
  rw [Asn1Spec.base128]; simp [h]

theorem base128_one (n : Nat) (h : n < 128) : Asn1Spec.base128 n = [n] := by
  rw [Asn1Spec.base128]; simp [h]

theorem base128_eq_b7Digits (n : Nat) :
    Asn1Spec.base128 n = b7Digits n (Asn1Spec.base128 n).length := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 128
    · rw [base128_one _ h]; simp [b7Digits, Nat.mod_eq_of_lt h]
    · have ih' := ih (n / 128) (by omega)
      rw [base128_split n h, List.length_append, List.length_singleton, b7Digits_succ, ← ih']

theorem base128_length_of : ∀ (L n : Nat), 1 ≤ L → 128 ^ (L - 1) ≤ n → n < 128 ^ L →
    (Asn1Spec.base128 n).length = L := by
  intro L
  induction L with
  | zero => intro n h; omega
  | succ L ih =>
    intro n _ hlo hhi
    by_cases hL : L = 0
    · subst hL; simp at hhi; rw [base128_one _ hhi]; rfl
    · simp only [Nat.add_sub_cancel] at hlo
      have h128 : 128 ≤ 128 ^ L := by
        calc 128 = 128 ^ 1 := rfl
          _ ≤ 128 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
      rw [base128_split n (by omega), List.length_append, List.length_singleton]
      have hpow : 128 ^ (L - 1) * 128 = 128 ^ L := by rw [← pow_succ]; congr 1; omega
      rw [ih (n / 128) (by omega) ?_ ?_]
      · rw [Nat.le_div_iff_mul_le (by decide), hpow]; exact hlo
      · rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]; exact hhi

theorem base128_len_log (n : Nat) (h31 : 31 ≤ n) :
    (Asn1Spec.base128 n).length = (Nat.log 2 n + 1 + 6) / 7 := by
  have hLlo : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have h128 : ∀ x, (128 : Nat) ^ x = 2 ^ (7 * x) := fun x => by
    rw [show (128 : Nat) = 2 ^ 7 by rfl, ← pow_mul]
  have hge : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hsucc : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) _
  apply base128_length_of ((Nat.log 2 n + 1 + 6) / 7) n (by omega)
  · rw [h128]; exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hge
  · rw [h128]; exact lt_of_lt_of_le hsucc (Nat.pow_le_pow_right (by decide) (by omega))

theorem b7Digits_ne_nil (n r : Nat) (hr : 1 ≤ r) : b7Digits n r ≠ [] := by
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  simp [b7Digits]

theorem markContinuation_b7 (n : Nat) : ∀ r, 1 ≤ r →
    (Asn1Spec.markContinuation (b7Digits n r)).map UInt8.toNat = tagGroups n r := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro _
    by_cases hr : r = 0
    · subst hr
      have hd : n / 128 ^ 0 % 128 < 128 := Nat.mod_lt _ (by decide)
      simp only [b7Digits, tagGroups, Asn1Spec.markContinuation, List.map_cons, List.map_nil,
        ↓reduceIte, Nat.add_zero]
      rw [Asn1Spec.uint8_ofNat_toNat_of_lt _ (by omega)]
    · have hne := b7Digits_ne_nil n r (by omega)
      obtain ⟨e, rest, hcons⟩ := List.exists_cons_of_ne_nil hne
      have hd : n / 128 ^ r % 128 < 128 := Nat.mod_lt _ (by decide)
      have hstep : b7Digits n (r + 1) = n / 128 ^ r % 128 :: b7Digits n r := rfl
      rw [hstep, hcons, Asn1Spec.markContinuation_cons_cons, ← hcons, List.map_cons,
        ih (by omega), Asn1Spec.uint8_ofNat_toNat_of_lt _ (by omega)]
      simp [tagGroups, hr]

/-- The length half of the writer: after an identifier of up to seven
octets, it writes the DER length octets of any definite length. -/
theorem finish_spec (h : asn1.Header) (bytes : Array U8 16#usize) (used n : Usize)
    (hl : h.length = .Definite n) (hu : used.val ≤ 7) :
    ∃ p : asn1.PutHeader, asn1.Header.finish_emitter h bytes used = ok (.Ok p) ∧
      (p.bytes.val.take p.len.val).map (·.val) =
        (bytes.val.take used.val).map (·.val) ++ (Asn1Spec.lengthOctets n.val).map UInt8.toNat := by
  have h8 := usize_base256_len n
  rw [lengthOctets_toNat n.val (by omega)]
  by_cases hs : n.val ≤ 127
  · simp only [hs, ↓reduceIte]
    exact finish_emitter_short_effect h bytes used n hl hu hs
  · simp only [hs, ↓reduceIte]
    obtain ⟨out⟩ := finish_emitter_long_effect h bytes used n hl hu (by omega)
    have hlen : (Asn1Spec.base256 n.val).length = out.w := by
      rw [base256_len_log n.val (by omega), out.wEq]
    refine ⟨out.p, out.call, ?_⟩
    rw [out.bytesEq, hlen, base256_eq_beDigits n.val, hlen]

/-- The bytes the writer builds, as the spec's octets. -/
theorem octets_of_nat (l : List U8) (spec : List UInt8)
    (h : l.map (·.val) = spec.map UInt8.toNat) :
    l.map (fun b => UInt8.ofNat b.val) = spec := by
  have e : l.map (fun b => UInt8.ofNat b.val) = (l.map (·.val)).map UInt8.ofNat := by
    simp [List.map_map, Function.comp_def]
  rw [e, h, List.map_map]
  conv => rhs; rw [← List.map_id spec]
  apply List.map_congr_left
  intro x _
  exact Asn1Spec.uint8_eq_ofNat x

/-- The writer for a tag number from 0 to 30. -/
theorem header_encode_low (tag : asn1.Tag) (n : Usize) (hnum : tag.number.val ≤ 30) :
    ∃ p : asn1.PutHeader, asn1.Header.emitter (asn1.Header.mk tag (.Definite n)) .Der = ok (.Ok p) ∧
      (p.bytes.val.take p.len.val).map (fun b => UInt8.ofNat b.val) =
        Asn1Spec.identifierOctets
          ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant tag.class).val.toNat,
            tag.number.val⟩ tag.constructed ++
        Asn1Spec.lengthOctets n.val := by
  obtain ⟨b0, hb0, hid⟩ := Asn1Codec.short_identifier_emit (asn1.Header.mk tag (.Definite n)) (by simp; omega)
  have hb0' : Asn1Spec.identifierOctets
      ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant tag.class).val.toNat,
        tag.number.val⟩ tag.constructed = [UInt8.ofNat b0.val] := by
    rw [← tagClass_ofBits]; exact hid
  obtain ⟨u1, hput, hu1⟩ := put_effect (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0
    (by simp [Array.to_slice])
  have hb1 : (Array.from_slice (Array.repeat 16#usize 0#u8)
      (Slice.set (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0)).val =
        (Array.repeat 16#usize 0#u8).val.set 0 b0 := by
    simp [Array.to_slice, Slice.set_val_eq]
  obtain ⟨p, hrun, hval⟩ := finish_spec (asn1.Header.mk tag (.Definite n))
    (Array.from_slice (Array.repeat 16#usize 0#u8)
      (Slice.set (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0)) u1 n rfl
    (by simp at hu1; omega)
  refine ⟨p, header_emitter_low_effect tag n b0 u1 p hnum hb0 hput hrun, ?_⟩
  apply octets_of_nat
  rw [hval, hb1, hu1, hb0']
  simp [Array.repeat_val]

/-- The writer for a tag number from 31 up. -/
theorem header_encode_high (tag : asn1.Tag) (n : Usize) (hnum : 31 ≤ tag.number.val) :
    ∃ p : asn1.PutHeader, asn1.Header.emitter (asn1.Header.mk tag (.Definite n)) .Der = ok (.Ok p) ∧
      (p.bytes.val.take p.len.val).map (fun b => UInt8.ofNat b.val) =
        Asn1Spec.identifierOctets
          ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant tag.class).val.toNat,
            tag.number.val⟩ tag.constructed ++
        Asn1Spec.lengthOctets n.val := by
  obtain ⟨b0, hb0, hid⟩ := Asn1Codec.high_identifier_first (asn1.Header.mk tag (.Definite n)) hnum
  have hb0' : Asn1Spec.identifierOctets
      ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant tag.class).val.toNat,
        tag.number.val⟩ tag.constructed =
        UInt8.ofNat b0.val :: Asn1Spec.markContinuation (Asn1Spec.base128 tag.number.val) := by
    rw [← tagClass_ofBits]; exact hid
  obtain ⟨u1, hput, hu1⟩ := put_effect (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0
    (by simp [Array.to_slice])
  have hu1' : u1.val = 1 := by simp at hu1; exact hu1
  have hb1 : (Array.from_slice (Array.repeat 16#usize 0#u8)
      (Slice.set (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0)).val =
        (Array.repeat 16#usize 0#u8).val.set 0 b0 := by
    simp [Array.to_slice, Slice.set_val_eq]
  obtain ⟨tout⟩ := put_tag_number_effect
    (Array.to_slice (Array.from_slice (Array.repeat 16#usize 0#u8)
      (Slice.set (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0))) u1 tag.number hnum
    (by simp [Array.to_slice]; omega)
  have hlen128 : (Asn1Spec.base128 tag.number.val).length = tout.w := by
    rw [base128_len_log tag.number.val hnum, tout.wEq]
  have hval3 : (tout.s'.val.take tout.u'.val).map (·.val) =
      ((Array.to_slice (Array.from_slice (Array.repeat 16#usize 0#u8)
        (Slice.set (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0))).val.take u1.val).map (·.val) ++
        (Asn1Spec.markContinuation (Asn1Spec.base128 tag.number.val)).map UInt8.toNat := by
    rw [tout.bytesEq, base128_eq_b7Digits tag.number.val, hlen128, markContinuation_b7 _ _ tout.wLo]
  have hb2 : (Array.from_slice (Array.from_slice (Array.repeat 16#usize 0#u8)
      (Slice.set (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0)) tout.s').val = tout.s'.val :=
    Array.from_slice_val _ _ (by rw [tout.lenEq]; simp [Array.to_slice])
  obtain ⟨p, hrun, hval⟩ := finish_spec (asn1.Header.mk tag (.Definite n))
    (Array.from_slice (Array.from_slice (Array.repeat 16#usize 0#u8)
      (Slice.set (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0)) tout.s') tout.u' n rfl
    (by have := tout.uVal; have := tout.wHi; omega)
  refine ⟨p, header_emitter_high_effect tag n b0 u1 tout.s' tout.u' p hnum hb0 hput tout.call hrun, ?_⟩
  apply octets_of_nat
  rw [hval, hb2, hval3, hu1']
  simp only [Array.to_slice, hb1, Array.repeat_val, hb0', List.map_cons, List.cons_append,
    List.map_append, List.append_assoc]
  simp

/-- X.690 8.1.2.2, 8.1.2.4, 8.1.3, 10.1, sender side. For every tag number
and every definite length, the translated DER header writer builds exactly
the identifier octets and the length octets the spec writes. -/
theorem header_encode_rfc (tag : asn1.Tag) (n : Usize) :
    ∃ p : asn1.PutHeader, asn1.Header.emitter (asn1.Header.mk tag (.Definite n)) .Der = ok (.Ok p) ∧
      (p.bytes.val.take p.len.val).map (fun b => UInt8.ofNat b.val) =
        Asn1Spec.identifierOctets
          ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant tag.class).val.toNat,
            tag.number.val⟩ tag.constructed ++
        Asn1Spec.lengthOctets n.val := by
  by_cases hnum : tag.number.val ≤ 30
  · exact header_encode_low tag n hnum
  · exact header_encode_high tag n (by omega)

/-- X.690 8.1.3.5 and 10.1: every definite length the translated DER writer
takes is one the long form can express (`LengthEncodable`), and the header
it writes carries exactly the spec's length octets. -/
theorem header_encode_length_rfc (tag : asn1.Tag) (n : Usize) :
    ∃ p : asn1.PutHeader, asn1.Header.emitter (asn1.Header.mk tag (.Definite n)) .Der = ok (.Ok p) ∧
      Asn1Spec.LengthEncodable n.val ∧
      (p.bytes.val.take p.len.val).map (fun b => UInt8.ofNat b.val) =
        Asn1Spec.identifierOctets
          ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant tag.class).val.toNat,
            tag.number.val⟩ tag.constructed ++
        Asn1Spec.lengthOctets n.val := by
  obtain ⟨p, hp, hb⟩ := header_encode_rfc tag n
  refine ⟨p, hp, ?_, hb⟩
  unfold Asn1Spec.LengthEncodable
  have := usize_base256_len n
  omega

theorem class_of_bits_inj (a b : asn1.Class)
    (h : Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant a).val.toNat =
      Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant b).val.toNat) : a = b := by
  rw [← tagClass_ofBits, ← tagClass_ofBits] at h
  cases a <;> cases b <;> first | rfl | (simp [Asn1Codec.tagClass] at h)

/-- X.690 8.1.2, 8.1.3, 10.1, the round trip. For every tag number and
every definite length, the translated DER writer
builds the spec's identifier and length octets, and the translated DER
reader, fed those octets and anything after them, gives back the same
header having taken exactly the written octets. -/
theorem header_round_trip (tag : asn1.Tag) (n : Usize) (rest : List U8) :
    ∃ (p : asn1.PutHeader) (s s' : asn1.GetHeader),
      asn1.Header.emitter (asn1.Header.mk tag (.Definite n)) .Der = ok (.Ok p) ∧
      (p.bytes.val.take p.len.val).map (fun b => UInt8.ofNat b.val) =
        Asn1Spec.identifierOctets
          ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant tag.class).val.toNat,
            tag.number.val⟩ tag.constructed ++
        Asn1Spec.lengthOctets n.val ∧
      (do let q ← asn1.Header.parser .Der
          (p.bytes.val.take p.len.val ++ rest).foldlM
            asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte q) = ok s ∧
      asn1.GetHeader.Insts.Fictionet_codecMachineSourceResultFedHeaderError.next s =
        ok (some (.Ok (.Last (asn1.Header.mk tag (.Definite n)))), s') ∧
      ((p.bytes.val.take p.len.val ++ rest).drop s.octets.val).map (fun b => UInt8.ofNat b.val) =
        rest.map (fun b => UInt8.ofNat b.val) := by
  obtain ⟨p, hp, hbytes⟩ := header_encode_rfc tag n
  let t : Asn1Spec.Tag :=
    ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant tag.class).val.toNat, tag.number.val⟩
  have henc : Asn1Spec.LengthEncodable n.val := by
    unfold Asn1Spec.LengthEncodable
    have := usize_base256_len n
    omega
  have hmap : (p.bytes.val.take p.len.val ++ rest).map (fun b => UInt8.ofNat b.val) =
      Asn1Spec.identifierOctets t tag.constructed ++
        (Asn1Spec.lengthOctets n.val ++ rest.map (fun b => UInt8.ofNat b.val)) := by
    rw [List.map_append, hbytes, List.append_assoc]
  have hid : Asn1Spec.readIdentifier ((p.bytes.val.take p.len.val ++ rest).map
      (fun b => UInt8.ofNat b.val)) =
      .ok (t, tag.constructed, Asn1Spec.lengthOctets n.val ++ rest.map (fun b => UInt8.ofNat b.val)) := by
    rw [hmap, Asn1Spec.readIdentifier_build]
  have hlen := Asn1Spec.readLength_build n.val henc (rest.map (fun b => UInt8.ofNat b.val))
  obtain ⟨s, s', h, hdec⟩ :=
    Asn1Header.header_decode_complete _ t tag.constructed _ _ n.val hid hlen
      (by simp [t]; scalar_tac) (by scalar_tac)
  have hrun : (do let q ← asn1.Header.parser .Der; (p.bytes.val.take p.len.val ++ rest).foldlM asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte q) = ok s := by tauto
  have hnext : asn1.GetHeader.Insts.Fictionet_codecMachineSourceResultFedHeaderError.next s =
      ok (some (.Ok (.Last h)), s') := by tauto
  have ht : t = ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant h.tag.class).val.toNat,
      h.tag.number.val⟩ := by tauto
  have hc : tag.constructed = h.tag.constructed := by tauto
  have hlenm : ∃ m : Usize, h.length = .Definite m ∧ m.val = n.val := by tauto
  have hdrop : ((p.bytes.val.take p.len.val ++ rest).drop s.octets.val).map
      (fun b => UInt8.ofNat b.val) = rest.map (fun b => UInt8.ofNat b.val) := by tauto
  obtain ⟨m, hm, hmv⟩ := hlenm
  have hclass : h.tag.class = tag.class := by
    have := congrArg Asn1Spec.Tag.cls ht
    exact (class_of_bits_inj _ _ this).symm
  have hnumber : h.tag.number = tag.number := by
    have := congrArg Asn1Spec.Tag.number ht
    exact (UScalar.eq_of_val_eq this).symm
  have hh : h = asn1.Header.mk tag (.Definite n) := by
    obtain ⟨⟨hc', hco, hnu⟩, hl⟩ := h
    simp only at hclass hnumber hc hm
    subst hclass hnumber hm
    have : m = n := UScalar.eq_of_val_eq hmv
    subst this
    rw [← hc]
  subst hh
  refine ⟨p, s, s', ?_⟩
  refine ⟨hp, hbytes, hrun, ?_⟩
  exact ⟨hnext, hdrop⟩

end Asn1Encode
