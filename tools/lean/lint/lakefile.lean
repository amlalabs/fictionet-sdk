import Lake
open Lake DSL

/-!
The fragile-site inventory (`FragileLint.lean` says what it writes):
`cargo xtask lint sites` loads this library into `lean` as a plugin and
writes the inventory of the whole tree.
-/

package toolsLint where
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

-- One root, so its shared library is a plugin (`FragileLint:shared`).
@[default_target] lean_lib FragileLint where
  globs := #[.andSubmodules `FragileLint]
