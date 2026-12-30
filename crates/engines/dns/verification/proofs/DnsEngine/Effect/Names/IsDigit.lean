import FictionetEngineDns

/-! # `names::is_digit`, the one place proofs read it -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Names

/-- `is_digit` says whether an octet is `0` to `9` in ASCII. -/
@[step] theorem is_digit_spec (octet : U8) :
    names.is_digit octet ⦃ (b : Bool) => b = true ↔ 48 ≤ octet.val ∧ octet.val ≤ 57 ⦄ := by
  simp only [names.is_digit, WP.spec_ok, Bool.and_eq_true, decide_eq_true_eq]
  exact Iff.rfl

end DnsEffect.Names
