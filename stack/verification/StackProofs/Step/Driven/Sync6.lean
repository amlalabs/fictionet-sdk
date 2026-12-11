import StackProofs.Lemmas.Driven.Holds
import StackProofs.Lemmas.Driven.Sync6

/-! # The driven step `sync6Same`: `sync6` when IPv6's configuration has not moved

`Stack::sync6` (`stack/src/lib.rs:717`) compares the link's Neighbor
Discovery generation with the one IP was last configured at; when they
are equal it answers `false` and changes nothing. That is the call
`Call.sync6Same`; a `sync6` that reconfigures IP (`configure6`, answering
`true`) changes IP's host and is Stage B. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

variable {R MB : Usize}

variable {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
variable {E₁ E₂ E₃ E₄ Q₁ A₁ Q₂ A₂ Q₃ X₃ Q₄ X₄ : Type}
variable {B₁ U₁ W₁ D₁ B₂ U₂ W₂ D₂ B₃ U₃ W₃ D₃ B₄ U₄ W₄ D₄ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
  {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {Rel₁ : LinkState → List E₁ → List (LinkEv Q₁ A₁) → Prop}
  {Rel₂ : IpState R MB → List E₂ → List (IpEv Q₂ A₂) → Prop}
  {Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop}
  {Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ → List (UdpEv Q₄ X₄) → Prop}

/-- **`sync6` returns** from any stack whose `configure6` returns. When
IPv6's configuration has not moved it answers `false` at once; when it has,
it runs `configure6`, whose return (`Configure6Returns`) is Stage B's and
is a hypothesis here. -/
theorem sync6_step_returns (c6 : ∀ st : Stack R MB, ∃ r, Stack.configure6 st = ok r) (st : Stack R MB) :
    ∃ r, Stack.sync6 st = ok r :=
  sync6_returns (c6 st)

/-- **The step `sync6Same`.** From a related state, a `sync6` that answers
`false` keeps the relation: no part's log grows and nothing crosses. -/
theorem sync6Same_keeps {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)}
    {H : List (DrivenEv Q₃ X₃ Q₄ X₄)} (hrel : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H) {st' : Stack R MB}
    (run : Stack.sync6 s.stack = ok (false, st')) :
    ∃ H', StackWithin r₁ r₂ r₃ r₄ (Rel Rel₁ Rel₂ Rel₃ Rel₄) g s.stack.last_now
      { s with stack := st' } H' ∧ Crossed .quiet H H' := by
  cases sync6_false run
  obtain ⟨h₁, h₂, hp, h₃, h₄, o₁, o₂, o₃, o₄, j, own⟩ := rel_holds (r₁ := r₁) (r₂ := r₂)
    (r₃ := r₃) (r₄ := r₄) hrel s.stack.last_now
  exact ⟨H, within_of_holds (s' := { s with stack := s.stack }) o₁ o₂ o₃ o₄ j own, rfl, rfl⟩

end StackDriven
