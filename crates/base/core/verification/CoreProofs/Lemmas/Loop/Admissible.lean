module

public import Aeneas
import all Aeneas.Std.Primitives
import all Init.Internal.Order.Basic

@[expose] public section

/-! # What fixpoint induction may carry through a loop

Aeneas writes a loop as a function defined by `partial_fixpoint`; a proof by
its `fixpoint_induct` must show the property it carries is admissible. The
property every loop proof carries is the same: each answer the function
gives meets a relation. `returns_admissible` proves it once, for one
answer; `answers_admissible` for every answer of a call, and
`answers_admissible1` to `answers_admissible5` for every answer of a
function of one to five arguments. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Loop

section
unseal Result

/-- That a call answering `value` implies a fact is admissible. -/
theorem returns_admissible {γ : Type} (value : γ) (property : Prop) :
    Lean.Order.admissible (fun call : Result γ => call = ok value → property) := by
  intro chain isChain proved returns
  exact proved _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem (c := chain) (value := value) isChain
    returns) rfl

end

/-- That every answer of a call meets `P` is admissible. -/
theorem answers_admissible {γ : Type} (P : γ → Prop) :
    Lean.Order.admissible (fun call : Result γ => ∀ r, call = ok r → P r) := by
  apply Lean.Order.admissible_pi
  intro r
  exact returns_admissible r (P r)

/-- That every answer of a function of one argument meets `P` is admissible. -/
theorem answers_admissible1 {α : Sort _} {γ : Type} (P : α → γ → Prop) :
    Lean.Order.admissible (fun f : α → Result γ => ∀ a r, f a = ok r → P a r) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply (fun a (call : Result γ) => ∀ r, call = ok r → P a r) a
    (answers_admissible (P a))

/-- That every answer of a function of two arguments meets `P` is admissible. -/
theorem answers_admissible2 {α β : Sort _} {γ : Type} (P : α → β → γ → Prop) :
    Lean.Order.admissible (fun f : α → β → Result γ => ∀ a b r, f a b = ok r → P a b r) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply (fun a (g : β → Result γ) => ∀ b r, g b = ok r → P a b r) a
    (answers_admissible1 (P a))

/-- That every answer of a function of three arguments meets `P` is admissible. -/
theorem answers_admissible3 {α β δ : Sort _} {γ : Type} (P : α → β → δ → γ → Prop) :
    Lean.Order.admissible
      (fun f : α → β → δ → Result γ => ∀ a b d r, f a b d = ok r → P a b d r) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply
    (fun a (g : β → δ → Result γ) => ∀ b d r, g b d = ok r → P a b d r) a
    (answers_admissible2 (P a))

/-- That every answer of a function of four arguments meets `P` is admissible. -/
theorem answers_admissible4 {α β δ ε : Sort _} {γ : Type} (P : α → β → δ → ε → γ → Prop) :
    Lean.Order.admissible
      (fun f : α → β → δ → ε → Result γ => ∀ a b d e r, f a b d e = ok r → P a b d e r) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply
    (fun a (g : β → δ → ε → Result γ) => ∀ b d e r, g b d e = ok r → P a b d e r) a
    (answers_admissible3 (P a))

/-- That every answer of a function of five arguments meets `P` is admissible. -/
theorem answers_admissible5 {α β δ ε ζ : Sort _} {γ : Type} (P : α → β → δ → ε → ζ → γ → Prop) :
    Lean.Order.admissible
      (fun f : α → β → δ → ε → ζ → Result γ =>
        ∀ a b d e z r, f a b d e z = ok r → P a b d e z r) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply
    (fun a (g : β → δ → ε → ζ → Result γ) => ∀ b d e z r, g b d e z = ok r → P a b d e z r) a
    (answers_admissible4 (P a))

end Loop
