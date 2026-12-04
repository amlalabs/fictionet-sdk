import Lake
open Lake DSL

/-!
The fragile-proof lint and the site inventory (`FragileLint.lean` says what
each refuses and writes). A package turns the lint on with
`plugins := #[`@toolsLint/FragileLint:shared]`; `cargo xtask lint sites`
writes the inventory of the whole tree, and `cargo xtask lint test` builds
the files of `test/`, each of which must fail on the rule it names.
-/

package toolsLint where
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

-- One root, so its shared library is a plugin (`FragileLint:shared`).
@[default_target] lean_lib FragileLint where
  globs := #[.andSubmodules `FragileLint]
