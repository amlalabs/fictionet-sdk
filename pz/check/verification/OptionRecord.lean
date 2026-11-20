import FictionetPzCheckPz

/-! # A variable-size record

`option` (`pz/check/src/lib.rs`) reads a type-length-value option: the
checked two-octet head (`OptionHead::parse`), then the value its length
counts, cut with `fictionet_pz::take`. Its theorem is over the translation,
from the head's generated `parse_eq` and the shared `take_spec`. -/

open Aeneas Aeneas.Std Result fictionet_pz_check

namespace OptionRecord

/-- `option` on every slice: too short for the head or the value is
`OptionCut`, a length below two is `OptionLength`; otherwise the head, the
`length - 2` octets after it, and the octets after those. -/
theorem option_spec (s : Slice U8) :
    option s ⦃ r =>
      if s.val.length < 2 then r = .Err .OptionCut
      else if s.val[1]!.val < 2 then r = .Err .OptionLength
      else if s.val.length < s.val[1]!.val then r = .Err .OptionCut
      else ∃ head value after, r = .Ok (head, value, after) ∧
        head.kind = s.val[0]! ∧ head.length = s.val[1]! ∧
        value.val = (s.val.drop 2).take (s.val[1]!.val - 2) ∧
        after.val = s.val.drop s.val[1]!.val ⦄ := by
  unfold option
  rw [OptionHead.parse_eq]
  unfold Pz.parseOf
  by_cases h2 : s.val.length < 2
  · simp [h2]
  · have h2' : ¬ s.length < (2#usize).val := by simpa [Slice.length] using h2
    have hk : (OptionHead.ofBytes (Pz.headOf 2#usize s h2')).kind = s.val[0]! := by
      simp [OptionHead.ofBytes, Pz.headOf_val]
    have hl : (OptionHead.ofBytes (Pz.headOf 2#usize s h2')).length = s.val[1]! := by
      simp [OptionHead.ofBytes, Pz.headOf_val]
    simp only [h2', ↓reduceDIte, OptionHead.check, hl]
    by_cases hb : s.val[1]!.val < 2
    · have : s.val[1]! < 2#u8 := by scalar_tac
      simp only [this, ↓reduceIte, bind_ok, WP.spec_ok, h2, hb]
    · have : ¬ s.val[1]! < 2#u8 := by scalar_tac
      simp only [this, ↓reduceIte, bind_ok]
      step as ⟨i, hi⟩
      have hc : (core.convert.num.FromUsizeU8.from i).val = s.val[1]!.val - 2 := by
        rw [core.convert.num.FromUsizeU8.from_val_eq, hi, hl]
      simp only [lift, bind_ok]
      step with Pz.take_spec as ⟨o, ho⟩
      have hd : (s.drop 2#usize).val = s.val.drop 2 := by simp [Slice.drop]
      have hdl : (s.drop 2#usize).length = s.val.length - 2 := by simp [Slice.length, Slice.drop]
      rw [hc, hdl, hd] at ho
      by_cases hv : s.val.length < s.val[1]!.val
      · have : s.val.length - 2 < s.val[1]!.val - 2 := by omega
        simp only [this, ↓reduceIte] at ho
        subst ho
        simp only [WP.spec_ok, h2, hb, hv, ↓reduceIte]
      · have : ¬ s.val.length - 2 < s.val[1]!.val - 2 := by omega
        simp only [this, ↓reduceIte] at ho
        obtain ⟨value, after, rfl, hvv, hav⟩ := ho
        refine (WP.spec_ok _).mpr ?_
        simp only [h2, hb, hv, ↓reduceIte]
        refine ⟨_, value, after, rfl, hk, hl, hvv, ?_⟩
        rw [hav, List.drop_drop]
        congr 1
        omega

end OptionRecord

#print axioms OptionRecord.option_spec
