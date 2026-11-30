module

public import DomainNames.Facts.Part

@[expose] public section

namespace DomainNameUriFacts

open DomainNames Wire

theorem hex_fold (b : Wire.Byte) : hex b =
    (digit b || (decide (97 ≤ (foldCase b).val) && decide ((foldCase b).val ≤ 102))) := by
  unfold hex foldCase
  split
  · rename_i h
    have hm : (b.val + 32) % 256 = b.val + 32 := Nat.mod_eq_of_lt (by omega)
    simp only [byte_val, hm]
    apply Bool.eq_iff_iff.mpr
    simp only [digit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · rename_i h
    apply Bool.eq_iff_iff.mpr
    simp only [digit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega

theorem regName_at (s : Bytes) (i : Nat) :
    regName (s.drop i) =
      if h : i < s.length then
        if s[i].val = 37 then
          if room : i + 3 ≤ s.length then
            hex s[i + 1] && hex s[i + 2] && regName (s.drop (i + 3))
          else false
        else (unreserved s[i] || subDelimiter s[i]) && regName (s.drop (i + 1))
      else true := by
  by_cases h : i < s.length
  · rw [List.drop_eq_getElem_cons h]
    conv_lhs => unfold regName
    simp only [h, ↓reduceDIte]
    by_cases hp : s[i].val = 37
    · simp only [hp, beq_self_eq_true, ↓reduceIte]
      by_cases enough : i + 3 ≤ s.length
      · have h1 : i + 1 < s.length := by omega
        have h2 : i + 2 < s.length := by omega
        simp only [enough, ↓reduceDIte]
        rw [List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons h2]
      · simp only [enough, ↓reduceDIte]
        have hl : (s.drop (i + 1)).length ≤ 1 := by simp only [List.length_drop]; omega
        cases ht : s.drop (i + 1) with
        | nil => rfl
        | cons b tail =>
          have he : tail = [] := by
            rw [ht, List.length_cons] at hl
            exact List.length_eq_zero_iff.mp (by omega)
          simp [he]
    · simp only [hp, beq_eq_false_iff_ne.mpr hp, Bool.false_eq_true, ↓reduceIte]
  · have hz : s.drop i = [] := List.drop_eq_nil_of_le (by omega)
    simp [h, hz, regName]

end DomainNameUriFacts
