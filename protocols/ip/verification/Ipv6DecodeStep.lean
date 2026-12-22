import Ipv6Walk

/-! # Two specs of one computation -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Ipv6DecodeStep

open Ipv6Walk

/-- Both specs of one computation hold of its value. -/
theorem spec_and {α : Type} {m : Result α} {P Q : α → Prop} (h1 : m ⦃ P ⦄) (h2 : m ⦃ Q ⦄) :
    m ⦃ r => P r ∧ Q r ⦄ := by
  obtain ⟨v, hv, hP⟩ := ok_of_spec h1
  obtain ⟨w, hw, hQ⟩ := ok_of_spec h2
  rw [hv, Result.ok.injEq] at hw
  subst hw
  rw [hv, WP.spec_ok]
  exact ⟨hP, hQ⟩

end Ipv6DecodeStep
