import Lake
open Lake DSL

require aeneas from "../../../../../../../../tools/aeneas/backends/lean"
require http_verification from "../../../http/lean"

package httpSourceProofs where
  packagesDir := "../../../../../../../../tools/aeneas/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

lean_lib HttpRust where
  roots := #[`HttpRust.Funs]
  globs := #[.submodules `HttpRust]
@[default_target] lean_lib Proofs
