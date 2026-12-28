import FictionetRouter.Groups.header_may_be_cut

/-! # Checking whether an IP packet may be fragmented

`header.may_be_cut` terminates on every slice of at least 7 octets. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Header

theorem may_be_cut_spec (p : Slice U8) (h7 : 7 ≤ p.length) :
    header.may_be_cut p ⦃ _ => True ⦄ := by
  unfold header.may_be_cut
  step as ⟨b0, _⟩
  step as ⟨_, _⟩
  step as ⟨b6, _⟩
  simp only [lift, bind_ok, WP.spec_ok]

end RouterProofs.Effect.Header
