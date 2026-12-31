module
public import Http1Engine.Effect.Core.Result
import all Init.Internal.Order.Basic
import all Aeneas.Std.Primitives
@[expose] public section

/-! # Induction over a loop of seven arguments -/

open Aeneas Aeneas.Std
open Lean.Order (admissible_pi admissible_apply)

namespace Http1EngineLengthBody

/-- The order on loops of four arguments, named to keep the search for the
order on seven short. -/
noncomputable abbrev fourOrder {d e f g γ : Type} : Lean.Order.CCPO (d → e → f → g → Result γ) := inferInstance

attribute [local instance] fourOrder in
theorem Ok.admissible7 {a b c d e f g : Type} {γ : Type} (P : a → b → c → d → e → f → g → γ → Prop) :
    Lean.Order.admissible (fun call : a → b → c → d → e → f → g → Result γ =>
      ∀ t u v w x y z, Ok (call t u v w x y z) (P t u v w x y z)) := by
  refine admissible_pi _ fun t => admissible_pi _ fun u => admissible_pi _ fun v =>
    admissible_pi _ fun w => admissible_apply (fun t (call : b → c → d → e → f → g → Result γ) =>
      ∀ x y z, Ok (call u v w x y z) (P t u v w x y z)) t <|
    admissible_apply (fun u (call : c → d → e → f → g → Result γ) =>
      ∀ x y z, Ok (call v w x y z) (P t u v w x y z)) u <|
    admissible_apply (fun v (call : d → e → f → g → Result γ) =>
      ∀ x y z, Ok (call w x y z) (P t u v w x y z)) v <|
    admissible_apply (fun w (call : e → f → g → Result γ) =>
      ∀ x y z, Ok (call x y z) (P t u v w x y z)) w (Ok.admissible3 (P t u v w))

end Http1EngineLengthBody
