import Lean

/-! # `#rests_on_foundations`

`#rests_on_foundations t₁ t₂ …` fails unless each `tᵢ` is a theorem that
rests, transitively, on Lean's foundations alone: `propext`,
`Classical.choice` and `Quot.sound` (`collectAxioms` walks every constant
its statement and proof use). So no `sorry`, `admit`, `axiom`,
`native_decide`, `bv_decide`, and no axiom of a translation or of Aeneas's
library, anywhere below it. A missing or renamed theorem fails too.

The release theorems of each library are listed this way in
`tools/lean/required/Required/<Lib>.lean`, modules of the build: `lake build`
checks them with everything else, and an unchanged file comes from the cache.
The RFC acceptance checker's check 5 is the same check for the theorems it
accepts. -/

open Lean Elab Command

namespace RestsOnFoundations

/-- Lean's foundations, the axioms a theorem may rest on. -/
def foundations : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

syntax (name := restsOnFoundations) "#rests_on_foundations" (ppSpace ident)+ : command

@[command_elab restsOnFoundations] def elabRestsOnFoundations : CommandElab := fun stx => do
  let `(#rests_on_foundations $ids*) := stx | throwUnsupportedSyntax
  for id in ids do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let some (.thmInfo _) := (← getEnv).find? name
      | do logErrorAt id m!"{name} is not a theorem"; continue
    let extra := (← liftCoreM <| collectAxioms name).filter (!foundations.contains ·)
    unless extra.isEmpty do
      logErrorAt id m!"{name} rests on {extra.toList}, not only on propext, Classical.choice \
        and Quot.sound"

end RestsOnFoundations
