import Batteries.Tactic.Lint

/-! # Environment linters of the hand-written Lean

Two Batteries environment linters (`@[env_linter]`), which `cargo xtask
verify` runs with `#lint only noAxiom noCompilerTrust in <prefix>` over the
declarations of every hand-written library, once `lake build` has built
them:

- `noAxiom`: no `axiom` declaration, whatever its attributes or doc comment.
  A theorem can rest only on Lean's foundations and on the translations'
  axioms, which the RFC acceptance checker (check 5) and
  `#rests_on_foundations` refuse on every accepted and release theorem.
- `noCompilerTrust`: no declaration rests, transitively, on an axiom that
  trusts Lean's compiler instead of its kernel (`trustsCompiler`): each use
  of `native_decide`, `decide +native` or `bv_decide` adds one, which
  `noAxiom` also reports as an axiom declaration.

A declaration that must break one on purpose (the acceptance checker's own
test of check 5) says so with Batteries' `@[nolint noAxiom]`. -/

open Lean Batteries.Tactic.Lint

namespace EnvLints

/-- Whether an axiom trusts Lean's compiler: the one Lean adds for each use
of `native_decide`, `decide +native` or `bv_decide`
(`<declaration>._native.<tactic>.ax_<i>_<j>`), or `Lean.ofReduceBool`,
`Lean.ofReduceNat` and `Lean.trustCompiler`, which older and newer Lean
versions use instead. -/
def trustsCompiler (axiomName : Name) : Bool :=
  axiomName.components.contains `_native ||
    [`Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler].contains axiomName

/-- An `axiom` declared in hand-written Lean. -/
@[env_linter] def noAxiom : Batteries.Tactic.Lint.Linter where
  noErrorsFound := "No axiom is declared."
  errorsFound := "AXIOMS DECLARED in hand-written Lean (prove it, or take it from a spec):"
  isLocal := true
  test declName := do
    match (← getEnv).find? declName with
    | some (.axiomInfo _) => return some "is an axiom declaration"
    | _ => return none

/-- A declaration that rests on an axiom trusting Lean's compiler. -/
@[env_linter] def noCompilerTrust : Batteries.Tactic.Lint.Linter where
  noErrorsFound := "No declaration rests on the compiler."
  errorsFound := "DECLARATIONS RESTING ON THE COMPILER (native_decide, decide +native, \
    bv_decide), not on the kernel:"
  test declName := do
    let trusted := (← collectAxioms declName).filter trustsCompiler
    if trusted.isEmpty then return none
    return some m!"rests on {trusted.toList}"

end EnvLints
