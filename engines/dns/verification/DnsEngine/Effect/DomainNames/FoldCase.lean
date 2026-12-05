import FictionetEngineDns

/-! # `fictionet_proto_domain_names::fold_case`, the one place proofs read it

`fold_case` maps an ASCII upper-case letter (`A` to `Z`, 65 to 90) to its
lower-case letter (32 more) and leaves every other octet as it is
(RFC 4343 3). Its value is `foldCase`. `fold_case_eq` is the only proof that
unfolds `fold_case`. -/

open Aeneas Aeneas.Std Result fictionet_proto_domain_names

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.DomainNames

/-- An octet with ASCII upper case folded to lower case. -/
def foldCase (b : U8) : U8 :=
  if h : 65 ≤ b.val ∧ b.val ≤ 90 then
    UScalar.ofNatCore (b.val + 32) (by have := h.2; change b.val + 32 < 256; omega)
  else b

theorem foldCase_val (b : U8) :
    (foldCase b).val = if 65 ≤ b.val ∧ b.val ≤ 90 then b.val + 32 else b.val := by
  unfold foldCase
  split
  · exact UScalar.ofNatCore_val_eq _
  · rfl

/-- The effect lemma of `fold_case`. -/
theorem fold_case_eq (b : U8) : fold_case b = ok (foldCase b) := by
  unfold fold_case
  by_cases hlo : b < 65#u8
  · have h : ¬ (65 ≤ b.val ∧ b.val ≤ 90) := by scalar_tac
    simp only [hlo, ↓reduceIte, foldCase, h, ↓reduceDIte]
  · by_cases hhi : b > 90#u8
    · have h : ¬ (65 ≤ b.val ∧ b.val ≤ 90) := by scalar_tac
      simp only [hlo, hhi, ↓reduceIte, foldCase, h, ↓reduceDIte]
    · have h : 65 ≤ b.val ∧ b.val ≤ 90 := by scalar_tac
      simp only [hlo, hhi, ↓reduceIte]
      obtain ⟨z, hz, hzv⟩ : ∃ z : U8, b + 32#u8 = ok z ∧ z.val = b.val + 32 := by
        have hs := UScalar.add_spec (x := b) (y := 32#u8) (by scalar_tac)
        revert hs
        cases b + 32#u8 <;> simp_all
      rw [hz]
      congr 1
      apply UScalar.eq_of_val_eq
      rw [hzv, foldCase_val]
      simp [h]

/-- Folding twice is folding once. -/
theorem foldCase_foldCase (b : U8) : foldCase (foldCase b) = foldCase b := by
  apply UScalar.eq_of_val_eq
  simp only [foldCase_val]
  split_ifs <;> omega

end DnsEffect.DomainNames
