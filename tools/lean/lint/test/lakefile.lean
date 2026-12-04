import Lake
open Lake DSL

/-!
The lint's tests, built by `cargo xtask lint test`. Each file is one module:
a file with `-- error: <message>` lines must fail to build with each of
those messages; a file with none must build. The package turns the lint on
as any package does, with the `plugins` line.
-/

require toolsLint from ".."

package toolsLintTest where
  leanOptions := #[⟨`autoImplicit, false⟩]
  plugins := #[`@toolsLint/FragileLint:shared]

-- A stand-in for a generated translation: exempt by its name and folder.
lean_lib FictionetLintTest where
  srcDir := "generated"

lean_lib LintTests where
  roots := #[`Clean, `DeepProjection, `WideConstructor, `WidePattern, `UnfoldOutsideEffect,
    `LoopOutsideEffect, `NativeLiteral, `WideConjunction, `LimitOverride, `LongFile,
    `Effect.Unfold, `Step.Base, `Step.Import]
