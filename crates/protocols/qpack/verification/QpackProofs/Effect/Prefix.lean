module

public import QpackProofs.Effect.Integer
import all FictionetProtoQpack.Groups.decoder_OVERHEAD
import all FictionetProtoQpack.Groups.decoder_base_of
import all FictionetProtoQpack.Groups.decoder_nonzero
import all FictionetProtoQpack.Groups.decoder_required_insert_count

@[expose] public section

set_option autoImplicit false

/-! # The field-section prefix arithmetic

`decoder::required_insert_count` and `decoder::base_of` turn the two prefix
integers of an encoded field section into the Required Insert Count and the
Base (RFC 9204 4.5.1.1 and 4.5.1.2). `required_insert_count_spec` and
`base_of_spec`: they compute the spec's `decodeRequiredInsertCount` and
`decodeBase`, and no machine operation overflows within the decoder's
domain. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_qpack

namespace QpackRefines

theorem overhead_val : decoder.OVERHEAD.val = 32 := by
  unfold decoder.OVERHEAD; rfl

theorem nonzero_eq (c : U64) :
    decoder.nonzero c = ok (if c.val = 0 then none else some c) := by
  unfold decoder.nonzero
  by_cases h : c = 0#u64
  · subst h
    rfl
  · have : c.val ≠ 0 := fun hv => h (UScalar.eq_of_val_eq (by rw [hv]; rfl))
    simp only [h, ↓reduceIte, this]

/-- RFC 9204 4.5.1.1: the translated reconstruction is the spec's, within the decoder's
domain (an insert count below 2^62, which 2^62 two-octet inserts would be needed to reach,
and an encoded value within the 62-bit limit), and what it reconstructs is at most the
insert count plus MaxEntries. -/
theorem required_insert_count_spec (maxCap : Usize) (inserted enc : U64)
    (hi : inserted.val < 2 ^ 62) (he : enc.val < 2 ^ 62) :
    ∃ r, decoder.required_insert_count maxCap inserted enc = ok r ∧
      r.map (fun v => v.val) = Qpack.decodeRequiredInsertCount maxCap.val inserted.val enc.val ∧
      ∀ v, r = some v → v.val ≤ inserted.val + maxCap.val / 32 := by
  unfold decoder.required_insert_count
  by_cases h0 : enc = 0#u64
  · have hv : enc.val = 0 := by rw [h0]; rfl
    simp only [h0, ↓reduceIte]
    refine ⟨some 0#u64, rfl, ?_, ?_⟩
    · simp [Qpack.decodeRequiredInsertCount]
    · intro v hv'
      cases hv'
      exact Nat.zero_le _
  · have hv : enc.val ≠ 0 := fun hv => h0 (UScalar.eq_of_val_eq (by rw [hv]; rfl))
    simp only [h0, ↓reduceIte]
    have hmc : maxCap.val < 2 ^ 64 := by
      have := maxCap.hBounds
      have : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := by
        cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
      omega
    obtain ⟨i, hi, hiv⟩ := UScalar.div_spec maxCap (y := decoder.OVERHEAD)
      (by rw [overhead_val]; decide)
    rw [overhead_val] at hiv
    have hme : (UScalar.cast .U64 i).val = maxCap.val / 32 := by
      rw [UScalar.cast_val_eq, hiv]
      exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
    simp only [hi, bind_ok, lift]
    generalize UScalar.cast .U64 i = me at hme
    have hM : maxCap.val / 32 < 2 ^ 59 := by omega
    obtain ⟨fr, hfr, hfrv⟩ := ok_of_spec (U64.mul_spec (x := 2#u64) (y := me) (by scalar_tac))
    have hfrv' : fr.val = 2 * (maxCap.val / 32) := by rw [hfrv, hme]; rfl
    simp only [hfr, bind_ok]
    by_cases hgt : enc > fr
    · have hgt' : fr.val < enc.val := (UScalar.lt_equiv _ _).mp hgt
      simp only [hgt, ↓reduceIte]
      refine ⟨none, rfl, ?_, fun _ h => by cases h⟩
      simp only [Qpack.decodeRequiredInsertCount, Qpack.maxEntries, hv, ↓reduceIte, ← hfrv',
        gt_iff_lt, hgt', Option.map_none]
    · have hle : enc.val ≤ fr.val := Nat.le_of_not_lt fun h => hgt ((UScalar.lt_equiv _ _).mpr h)
      simp only [hgt, ↓reduceIte]
      have hfr0 : fr.val ≠ 0 := by omega
      obtain ⟨mv, hmv, hmvv⟩ := ok_of_spec (U64.add_spec (x := inserted) (y := me)
        (by scalar_tac))
      rw [hme] at hmvv
      obtain ⟨i1, hi1, hi1v⟩ := UScalar.div_spec mv (y := fr) hfr0
      have hdm : mv.val / fr.val * fr.val ≤ mv.val := Nat.div_mul_le_self _ _
      obtain ⟨mw, hmw, hmwv⟩ := ok_of_spec (U64.mul_spec (x := i1) (y := fr)
        (by rw [hi1v]; scalar_tac))
      rw [hi1v] at hmwv
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U64.add_spec (x := mw) (y := enc) (by scalar_tac))
      obtain ⟨rq, hrq, hrqv, -⟩ := ok_of_spec (U64.sub_spec (x := i2) (y := 1#u64)
        (by have : (1#u64).val = 1 := rfl; omega))
      have h1 : (1#u64).val = 1 := rfl
      rw [h1] at hrqv
      simp only [hmv, hi1, hmw, hi2, hrq, bind_ok]
      have hric : mv.val / fr.val * fr.val + enc.val - 1 = rq.val := by
        rw [hrqv, hi2v, hmwv]
      have hspec : Qpack.decodeRequiredInsertCount maxCap.val inserted.val enc.val =
          (if rq.val > mv.val then (if rq.val ≤ fr.val then none else some (rq.val - fr.val))
            else some rq.val).bind (fun r => if r = 0 then none else some r) := by
        simp only [Qpack.decodeRequiredInsertCount, Qpack.maxEntries, hv, ↓reduceIte, ← hfrv',
          ← hmvv, hric, gt_iff_lt, Nat.not_lt.mpr hle]
        by_cases ha : mv.val < rq.val <;> by_cases hb : rq.val ≤ fr.val <;> simp [ha, hb]
      rw [hspec]
      by_cases hgt2 : rq > mv
      · have hgt2' : mv.val < rq.val := (UScalar.lt_equiv _ _).mp hgt2
        simp only [hgt2, hgt2', ↓reduceIte]
        by_cases hle2 : rq ≤ fr
        · have hle2' : rq.val ≤ fr.val := (UScalar.le_equiv _ _).mp hle2
          simp only [hle2, hle2', ↓reduceIte]
          exact ⟨none, rfl, rfl, fun _ h => by cases h⟩
        · have hle2' : ¬ rq.val ≤ fr.val := fun h => hle2 ((UScalar.le_equiv _ _).mpr h)
          simp only [hle2, hle2', ↓reduceIte]
          obtain ⟨i3, hi3, hi3v, -⟩ := ok_of_spec (U64.sub_spec (x := rq) (y := fr) (by omega))
          simp only [hi3, bind_ok, nonzero_eq]
          refine ⟨_, rfl, ?_, ?_⟩
          · rw [hi3v]
            by_cases hz : rq.val - fr.val = 0 <;> simp [hz, hi3v]
          · intro v hv'
            split at hv'
            · cases hv'
            · cases hv'
              rw [hi3v]
              omega
      · have hgt2' : ¬ mv.val < rq.val := fun h => hgt2 ((UScalar.lt_equiv _ _).mpr h)
        simp only [hgt2, hgt2', ↓reduceIte, nonzero_eq]
        refine ⟨_, rfl, ?_, ?_⟩
        · by_cases hz : rq.val = 0 <;> simp [hz]
        · intro v hv'
          split at hv'
          · cases hv'
          · cases hv'
            omega

/-- RFC 9204 4.5.1.2. -/
theorem base_of_spec (required delta : U64) (negative : Bool)
    (hr : required.val < 2 ^ 63) (hd : delta.val < 2 ^ 62) :
    ∃ r, decoder.base_of required negative delta = ok r ∧
      r.map (fun v => v.val) = Qpack.decodeBase required.val negative delta.val := by
  unfold decoder.base_of
  cases negative with
  | true =>
    by_cases hle : required ≤ delta
    · have hle' : required.val ≤ delta.val := (UScalar.le_equiv _ _).mp hle
      simp only [hle, ↓reduceIte]
      refine ⟨none, rfl, ?_⟩
      simp only [Qpack.decodeBase, hle', ↓reduceIte, Option.map_none]
    · have hlt : ¬ required.val ≤ delta.val := fun h => hle ((UScalar.le_equiv _ _).mpr h)
      simp only [hle, ↓reduceIte]
      obtain ⟨i, hi, hiv, -⟩ := ok_of_spec (U64.sub_spec (x := required) (y := delta) (by omega))
      obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec (U64.sub_spec (x := i) (y := 1#u64)
        (by have : (1#u64).val = 1 := rfl; omega))
      have h1 : (1#u64).val = 1 := rfl
      simp only [hi, hi1, bind_ok]
      refine ⟨_, rfl, ?_⟩
      simp only [Qpack.decodeBase, hlt, ↓reduceIte, Option.map_some]
      rw [hi1v, hiv, h1]
  | false =>
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := required) (y := delta) (by scalar_tac))
    simp only [Bool.false_eq_true, ↓reduceIte, hi, bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [Qpack.decodeBase, Bool.false_eq_true, ↓reduceIte, Option.map_some]
    rw [hiv]

end QpackRefines
