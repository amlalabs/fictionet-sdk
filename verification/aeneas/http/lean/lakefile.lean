import Lake
open Lake DSL

require aeneas from "../../.aeneas-lean"
require http_verification from "../../../http/lean"

package httpSourceProofs where
  packagesDir := "../../.aeneas-lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

lean_lib HttpRust where
  roots := #[`HttpRust.Funs]
  globs := #[.submodules `HttpRust]
@[default_target] lean_lib Proofs
