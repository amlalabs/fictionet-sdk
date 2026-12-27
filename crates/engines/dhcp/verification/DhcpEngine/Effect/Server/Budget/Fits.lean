import DhcpEngine.Lemmas.Server.Lib

/-! # `budget::fits`, the one place proofs read it

`fits config`: the replies fit (`sizes_fit`) and every broadcast address they
can carry is legal (`broadcasts_legal`).

Form: a check answering a `Bool`. `fits_true` is the iff for `true`; every
other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerBudget

/-- The effect lemma of `budget::fits`. -/
theorem fits_true (c : server.config.Config) :
    server.budget.fits c = ok true ↔
      server.budget.sizes_fit c = ok true ∧ server.budget.broadcasts_legal c = ok true := by
  unfold server.budget.fits
  rw [guard_true]

end DhcpServerBudget
