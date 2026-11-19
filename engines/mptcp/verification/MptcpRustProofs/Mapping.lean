import MptcpEngineSpec
import FictionetEngineMptcp.Groups.dss_Declaration_compatible
import FictionetEngineMptcp.Groups.dss_Declaration_fits_segment
import Aeneas.Std.Scalar.SaturatingOps

open Aeneas Aeneas.Std Result
open MptcpEngine fictionet_engine_mptcp

namespace MptcpRustProofs.Mapping

/-- The declaration view preserves the sequence coordinates and all wire metadata. -/
def view (d : dss.Declaration) : Declared where
  path := d.path.val
  dsn := d.dsn.val
  ssn := d.ssn.val
  dataLevelLength := d.data_level_length.val
  dataFin := d.data_fin
  checksum := d.checksum.map fun field => ⟨field.bv⟩
  wide := d.wide

private theorem data_length_spec (d : dss.Declaration) :
    d.data_length ⦃ n => n.val = (view d).dataLength ⦄ := by
  have widen (n : U16) : (UScalar.cast .U128 n).val = n.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U128_numBits_eq, Nat.mod_eq_of_lt (by scalar_tac)]
  have minusOne (n : U16) : (core.num.U16.saturating_sub n 1#u16).val = n.val - 1 := by
    simp only [core.num.U16.saturating_sub, UScalar.saturating_sub, Nat.zero_max,
      UScalar.val, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  unfold dss.Declaration.data_length
  cases fin : d.data_fin <;>
    simp [fin, widen, minusOne, view, Declared.dataLength, lift]

/-- RFC 8684 §§3.3.1 and 3.3.3: a finite mapping covers at least one
carried octet, or it is a standalone DATA_FIN with wire SSN zero. -/
def FitsSegment (d : Declared) (first length : Nat) (wireSsn : UInt32) : Prop :=
  if length = 0 then d.dataFin = true ∧ wireSsn = 0 ∧ d.dataLevelLength = 1
  else 0 < d.dataLength ∧ d.ssn < first + length ∧ first < d.ssn + d.dataLength

/-- Both outcomes agree with the wire requirement for all lifted positions.
The computation does not need to represent either interval's right edge. -/
theorem fits_segment_spec (d : dss.Declaration) (segment : dss.SegmentRange) (wireSsn : U32) :
    d.fits_segment segment wireSsn ⦃ fits => fits = true ↔
      FitsSegment (view d) segment.first_ssn.val segment.len_bytes.val ⟨wireSsn.bv⟩ ⦄ := by
  have zeroLen : segment.len_bytes.val = 0 ↔ segment.len_bytes = 0#usize := by
    constructor
    · intro h
      exact UScalar.eq_of_val_eq (by simpa using h)
    · intro h
      simp [h]
  have zeroSsn : (⟨wireSsn.bv⟩ : UInt32) = 0 ↔ wireSsn = 0#u32 := by
    constructor
    · intro h
      exact UScalar.eq_of_val_eq (congrArg UInt32.toNat h)
    · intro h
      subst h
      rfl
  have oneLen : d.data_level_length.val = 1 ↔ d.data_level_length = 1#u16 := by
    constructor
    · intro h
      exact UScalar.eq_of_val_eq (by simpa using h)
    · intro h
      simp [h]
  unfold dss.Declaration.fits_segment FitsSegment
  by_cases empty : segment.len_bytes = 0#usize
  · simp [empty, view, zeroSsn, oneLen]
  · have lenNonzero := fun h => empty (zeroLen.mp h)
    simp only [empty, ↓reduceIte]
    step with data_length_spec d as ⟨len, lenVal⟩
    change len.val = (view d).dataLength at lenVal
    rw [← lenVal]
    change (if len = 0#u128 then _ else _) ⦃ _ => _ ⦄
    split
    · rename_i zero
      simp [zero]
    · rename_i positive
      have lenPos : 0 < len.val := by
        apply Nat.pos_of_ne_zero
        intro zero
        exact positive (UScalar.eq_of_val_eq (by simpa using zero))
      have segmentPos := Nat.pos_of_ne_zero lenNonzero
      change (if segment.first_ssn < d.ssn then _ else _) ⦃ _ => _ ⦄
      split
      · rename_i before
        have ordered : segment.first_ssn.val < d.ssn.val := by scalar_tac
        step as ⟨distance, distanceVal⟩
        have hfit : segment.len_bytes.val ≤ UScalar.max .U128 := by
          have hmax := segment.len_bytes.hmax
          simp only [UScalar.max, UScalarTy.numBits] at hmax ⊢
          rcases System.Platform.numBits_eq with h | h <;> simp [h] at hmax ⊢ <;> omega
        step with UScalar.cast_inBounds_spec .U128 segment.len_bytes hfit as ⟨wide, widened⟩
        simp only [decide_eq_true_eq, UScalar.lt_equiv, view]
        omega
      · rename_i after
        have ordered : d.ssn.val ≤ segment.first_ssn.val := by scalar_tac
        step as ⟨distance, distanceVal⟩
        simp only [decide_eq_true_eq, UScalar.lt_equiv, view]
        omega

/-- On data-carrying segments the fit check agrees with the existing engine
rule. On empty segments `FitsSegment` uses the original wire SSN. -/
theorem fits_segment_nonempty (d : dss.Declaration) (segment : dss.SegmentRange) (wireSsn : U32)
    (r : Segment) (start : segment.first_ssn.val = r.seq)
    (length : segment.len_bytes.val = r.data.length) (nonempty : r.data ≠ []) :
    d.fits_segment segment wireSsn ⦃ fits => fits = mappingFits r (view d) ⦄ := by
  have positive : 0 < r.data.length := List.length_pos_iff.mpr nonempty
  have noEmpty : r.data.isEmpty = false := by simp [nonempty]
  apply WP.spec_mono (fits_segment_spec d segment wireSsn)
  intro fits h
  simp only [FitsSegment, start, length, Nat.ne_of_gt positive, ↓reduceIte] at h
  have compat : mappingFits r (view d) = true ↔
      0 < (view d).dataLength ∧ (view d).ssn < r.seq + r.data.length ∧
        r.seq < (view d).ssn + (view d).dataLength := by
    simp [mappingFits, noEmpty, and_assoc]
  exact Bool.eq_iff_iff.mpr (h.trans compat.symm)

private theorem covers_iff (d : Declared) (i : Nat) :
    d.covers i = true ↔ d.ssn ≤ i ∧ i < d.ssn + d.dataLength := by
  simp [Declared.covers]

private theorem compatible_ordered (a b : Declared) (path : a.path = b.path)
    (ordered : a.ssn ≤ b.ssn) (nonempty : 0 < b.dataLength) :
    Compatible a b ↔ a.ssn + a.dataLength ≤ b.ssn ∨ b.dsn = a.dsn + (b.ssn - a.ssn) := by
  constructor
  · intro compatible
    by_cases disjoint : a.ssn + a.dataLength ≤ b.ssn
    · exact Or.inl disjoint
    · have atA := (covers_iff a b.ssn).2 ⟨ordered, by omega⟩
      have atB := (covers_iff b b.ssn).2 ⟨Nat.le_refl _, by omega⟩
      have binding := compatible path b.ssn atA atB
      exact Or.inr (by omega)
  · rintro (disjoint | binding) _ n inA inB
    all_goals
      rw [covers_iff] at inA inB
      omega

private theorem compatible_symm (a b : Declared) : Compatible a b ↔ Compatible b a := by
  constructor <;> intro compatible path n inA inB <;>
    exact (compatible path.symm n inB inA).symm

private theorem compatible_empty (a b : Declared) (empty : a.dataLength = 0) : Compatible a b := by
  intro _ n inside _
  rw [covers_iff] at inside
  omega

private theorem compatible_later_spec (a b : dss.Declaration) (path : (view a).path = (view b).path)
    (ordered : a.ssn.val ≤ b.ssn.val) (nonempty : 0 < (view b).dataLength) :
    a.compatible_later b ⦃ taken => taken = true ↔ Compatible (view a) (view b) ⦄ := by
  unfold dss.Declaration.compatible_later
  step as ⟨distance, distanceValue⟩
  step with data_length_spec a as ⟨length, lengthValue⟩
  have binding := compatible_ordered (view a) (view b) path ordered nonempty
  change Compatible (view a) (view b) ↔
    a.ssn.val + (view a).dataLength ≤ b.ssn.val ∨
      b.dsn.val = a.dsn.val + (b.ssn.val - a.ssn.val) at binding
  split
  · rename_i disjoint
    have ge : length.val ≤ distance.val := by scalar_tac
    simp only [WP.spec_ok, true_iff, binding]
    exact Or.inl (by omega)
  · rename_i overlap
    have lt : distance.val < length.val := by scalar_tac
    have intersects : ¬ a.ssn.val + (view a).dataLength ≤ b.ssn.val := by omega
    rw [or_iff_right intersects] at binding
    split
    · rename_i backward
      have lower : b.dsn.val < a.dsn.val := by scalar_tac
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff, binding]
      omega
    · rename_i forward
      have lower : a.dsn.val ≤ b.dsn.val := by scalar_tac
      step as ⟨delta, deltaValue⟩
      simp only [decide_eq_true_eq, binding]
      constructor
      · intro same
        have : delta.val = distance.val := congrArg UScalar.val same
        omega
      · intro same
        exact UScalar.eq_of_val_eq (by omega)

/-- Translated compatibility is total and decides exactly the spec's
pointwise immutability condition, including at sequence-number endpoints. -/
theorem compatible_spec (a b : dss.Declaration) :
    a.compatible b ⦃ taken => taken = true ↔ Compatible (view a) (view b) ⦄ := by
  unfold dss.Declaration.compatible
  split
  · rename_i distinct
    simp only [WP.spec_ok, true_iff]
    intro same
    simp [UScalar.eq_of_val_eq same] at distinct
  · rename_i same
    have path : (view a).path = (view b).path := by simpa [view] using same
    step with data_length_spec a as ⟨first, firstLength⟩
    split
    · rename_i empty
      simp only [WP.spec_ok, true_iff]
      exact compatible_empty _ _ (by simp [← firstLength, empty])
    · rename_i hasFirst
      step with data_length_spec b as ⟨second, secondLength⟩
      split
      · rename_i empty
        simp only [WP.spec_ok, true_iff]
        exact (compatible_symm _ _).2 (compatible_empty _ _ (by simp [← secondLength, empty]))
      · rename_i hasSecond
        have pos (n : U128) (present : n ≠ 0#u128) : 0 < n.val := by
          by_contra! h
          exact present (UScalar.eq_of_val_eq (by scalar_tac))
        split
        · rename_i ordered
          exact compatible_later_spec a b path (by scalar_tac) (by rw [← secondLength]; exact pos _ hasSecond)
        · rename_i ordered
          rw [compatible_symm (view a) (view b)]
          exact compatible_later_spec b a path.symm (by scalar_tac) (by rw [← firstLength]; exact pos _ hasFirst)

/-- The current segment fit check accepts a finite non-FIN mapping on an
empty ACK if its sequence number falls inside the declared range. -/
theorem empty_segment_mapping_fits (tuple : Tuple) :
    mappingFits { path := 0, tuple, seq := 2 }
      { path := 0, dsn := 1, ssn := 1, dataLevelLength := 4,
        dataFin := false, checksum := none, wide := true } = true := rfl

#print axioms compatible_spec
#print axioms fits_segment_spec
#print axioms fits_segment_nonempty
#print axioms empty_segment_mapping_fits

end MptcpRustProofs.Mapping
