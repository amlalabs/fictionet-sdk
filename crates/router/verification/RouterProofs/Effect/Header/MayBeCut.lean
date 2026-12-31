import FictionetRouter.Groups.header_may_be_cut

/-! # Checking whether an IP packet may be fragmented

`header.may_be_cut` terminates on every slice of at least 7 octets, and only an IPv4 packet may be cut. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Header

theorem may_be_cut_spec (p : Slice U8) (h7 : 7 ≤ p.length) :
    header.may_be_cut p ⦃ b => b = true → p.val[0]!.val / 16 = 4 ⦄ := by
  unfold header.may_be_cut
  step as ⟨b0, first⟩
  step as ⟨version, is, _⟩
  step as ⟨b6, _⟩
  simp only [lift, bind_ok, WP.spec_ok, Bool.and_eq_true, decide_eq_true_eq]
  rintro ⟨four, -⟩
  rw [getElem!_pos p.val 0 (by scalar_tac), ← first, ← Nat.shiftRight_eq_div_pow _ 4, ← is, four]
  rfl

end RouterProofs.Effect.Header
