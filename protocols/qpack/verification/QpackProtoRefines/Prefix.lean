import FictionetProtoQpack
import Qpack.Facts.ProtoSpec

/-! # The field section prefix, on both sides

The translated `required_insert_count` of `protocols/qpack/src/qpack.rs`
against the spec's `Qpack.decodeRequiredInsertCount` (RFC 9204 section
4.5.1.1). The Rust takes the table's entry count; the spec takes its
capacity in octets and divides by 32 (`Qpack.maxEntries`). The Rust refuses
a sum past 64 bits, which the spec, over the naturals, never does; while
the inserts and three times the entries stay below 2^64 the two agree on
every encoded count. -/

open Aeneas Aeneas.Std Result

namespace QpackProtoRefines

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) : ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem lift_ok {α : Type} (x : α) : lift x = ok x := rfl

theorem u64_ne_zero {x : U64} (h : ¬ x = 0#u64) : x.val ≠ 0 :=
  fun e => h (UScalar.eq_of_val_eq (by simpa using e))

/-- RFC 9204 section 4.5.1.1, decoder: the Required Insert Count an encoded
one stands for, or none when no conformant encoder could have sent it. -/
theorem required_insert_count_spec (encoded max_entries inserted : U64) (cap : Nat)
    (hme : max_entries.val = Qpack.maxEntries cap)
    (hbound : inserted.val + 3 * max_entries.val ≤ U64.max) :
    ∃ r, fictionet_proto_qpack.qpack.required_insert_count encoded max_entries inserted = ok r ∧
      match r with
      | .Ok v => Qpack.decodeRequiredInsertCount cap inserted.val encoded.val = some v.val
      | .Err _ => Qpack.decodeRequiredInsertCount cap inserted.val encoded.val = none := by
  have hmax : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  unfold fictionet_proto_qpack.qpack.required_insert_count
  by_cases h0 : encoded = 0#u64
  · subst h0
    exact ⟨.Ok 0#u64, by simp, by simp [Qpack.decodeRequiredInsertCount]⟩
  have h0v := u64_ne_zero h0
  simp only [h0, ↓reduceIte, lift_ok, bind_ok]
  have hm := U64.checked_mul_bv_spec max_entries 2#u64
  cases hmo : U64.checked_mul max_entries 2#u64 with
  | none =>
    rw [hmo] at hm
    simp at hm; omega
  | some full =>
  rw [hmo] at hm
  obtain ⟨_, hfv, _⟩ := hm
  simp only
  have hfv' : full.val = 2 * Qpack.maxEntries cap := by rw [hfv, ← hme]; simp; omega
  have hspec0 : Qpack.decodeRequiredInsertCount cap inserted.val encoded.val =
      if encoded.val > full.val then none else
        let maxValue := inserted.val + Qpack.maxEntries cap
        let ric := maxValue / full.val * full.val + encoded.val - 1
        let ric? : Option Nat := if ric > maxValue then
          (if ric ≤ full.val then none else some (ric - full.val)) else some ric
        match ric? with
        | none => none
        | some r => if r = 0 then none else some r := by
    rw [hfv']
    simp only [Qpack.decodeRequiredInsertCount, h0v, ↓reduceIte]
    rfl
  by_cases hgt : encoded > full
  · have hgt' : encoded.val > full.val := hgt
    simp only [hgt, ↓reduceIte]
    exact ⟨_, rfl, by rw [hspec0]; simp [hgt']⟩
  have hle : encoded.val ≤ full.val := by
    have : ¬ encoded.val > full.val := hgt
    omega
  simp only [hgt, ↓reduceIte]
  have ha := U64.checked_add_bv_spec inserted max_entries
  cases hao : U64.checked_add inserted max_entries with
  | none =>
    rw [hao] at ha
    simp at ha; omega
  | some most =>
  rw [hao] at ha
  obtain ⟨_, hmv, _⟩ := ha
  simp only
  have hfpos : full.val ≠ 0 := by omega
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.div_spec most hfpos)
  have hprod : i.val * full.val ≤ most.val := by rw [hiv]; exact Nat.div_mul_le_self _ _
  obtain ⟨wr, hwr, hwrv⟩ := ok_of_spec (U64.mul_spec (x := i) (y := full) (by omega))
  obtain ⟨i1, hi1, hi1v, _⟩ := ok_of_spec (U64.sub_spec (x := encoded) (y := 1#u64) (by simp; omega))
  simp only [hi, bind_ok, hwr, hi1]
  have hs := U64.checked_add_bv_spec wr i1
  cases hso : U64.checked_add wr i1 with
  | none =>
    rw [hso] at hs
    simp at hs; simp at hi1v; omega
  | some req =>
  rw [hso] at hs
  obtain ⟨_, hrv, _⟩ := hs
  simp only
  have hric : most.val / full.val * full.val + encoded.val - 1 = req.val := by
    simp at hi1v
    rw [hrv, hwrv, hi1v, hiv]; omega
  have hmost : inserted.val + Qpack.maxEntries cap = most.val := by rw [hmv, hme]
  have hspec : Qpack.decodeRequiredInsertCount cap inserted.val encoded.val =
      (if req.val > most.val then (if req.val ≤ full.val then none else
        (if req.val - full.val = 0 then none else some (req.val - full.val)))
       else (if req.val = 0 then none else some req.val)) := by
    rw [hspec0]
    have hgtN : ¬ encoded.val > full.val := by omega
    simp only [hgtN, ↓reduceIte, hmost]
    simp only [hric]
    by_cases h1 : req.val > most.val
    · by_cases h2 : req.val ≤ full.val <;> simp [h1, h2]
    · simp [h1]
  by_cases hover : req > most
  · have hover' : req.val > most.val := hover
    simp only [hover, ↓reduceIte]
    by_cases hin : req ≤ full
    · have hin' : req.val ≤ full.val := hin
      simp only [hin, ↓reduceIte]
      exact ⟨_, rfl, by rw [hspec]; simp [hover', hin']⟩
    · have hin' : ¬ req.val ≤ full.val := hin
      simp only [hin, ↓reduceIte]
      obtain ⟨r1, hr1, hr1v, _⟩ := ok_of_spec (U64.sub_spec (x := req) (y := full) (by omega))
      simp only [hr1, bind_ok]
      by_cases hz : r1 = 0#u64
      · have hz' : r1.val = 0 := by rw [hz]; rfl
        simp only [hz, ↓reduceIte]
        exact ⟨_, rfl, by rw [hspec]; simp [hover', hin']; omega⟩
      · have hz' := u64_ne_zero hz
        simp only [hz, ↓reduceIte]
        exact ⟨_, rfl, by rw [hspec]; simp [hover', hin']; omega⟩
  · have hover' : ¬ req.val > most.val := hover
    simp only [hover, ↓reduceIte]
    by_cases hz : req = 0#u64
    · have hz' : req.val = 0 := by rw [hz]; rfl
      simp only [hz, ↓reduceIte]
      exact ⟨_, rfl, by rw [hspec]; simp [hz']⟩
    · have hz' := u64_ne_zero hz
      simp only [hz, ↓reduceIte]
      exact ⟨_, rfl, by rw [hspec]; simp [hover', hz']⟩

/-- RFC 9204 section 4.5.1.2, decoder: the Base a sign and Delta Base give
from the Required Insert Count, or none when it would be negative. The
Rust refuses a sum past 64 bits, which the spec, over the naturals, never
does; below that the two agree. -/
theorem base_of_spec (required delta : U64) (sign : Bool)
    (hbound : required.val + delta.val ≤ U64.max) :
    ∃ r, fictionet_proto_qpack.qpack.base_of required sign delta = ok r ∧
      match r with
      | .Ok v => Qpack.decodeBase required.val sign delta.val = some v.val
      | .Err _ => Qpack.decodeBase required.val sign delta.val = none := by
  unfold fictionet_proto_qpack.qpack.base_of
  cases sign with
  | true =>
    by_cases hle : required ≤ delta
    · have hle' : required.val ≤ delta.val := hle
      simp only [hle, ↓reduceIte]
      exact ⟨_, rfl, by simp [Qpack.decodeBase, hle']⟩
    · have hlt : ¬ required.val ≤ delta.val := hle
      simp only [hle, ↓reduceIte]
      obtain ⟨i, hi, hiv, -⟩ := ok_of_spec (U64.sub_spec (x := required) (y := delta) (by omega))
      obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec (U64.sub_spec (x := i) (y := 1#u64)
        (by simp; omega))
      simp only [hi, hi1, bind_ok]
      refine ⟨_, rfl, ?_⟩
      simp only [Qpack.decodeBase, hlt, ↓reduceIte, Option.some.injEq]
      simp at hi1v
      omega
  | false =>
    have ha := U64.checked_add_bv_spec required delta
    cases hao : U64.checked_add required delta with
    | none =>
      rw [hao] at ha
      simp at ha; omega
    | some b =>
      rw [hao] at ha
      obtain ⟨-, hbv, -⟩ := ha
      simp only [Bool.false_eq_true, ↓reduceIte, lift_ok, bind_ok]
      exact ⟨_, rfl, by simp [Qpack.decodeBase, hbv]⟩

end QpackProtoRefines
