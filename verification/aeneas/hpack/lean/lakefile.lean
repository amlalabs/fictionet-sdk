import Lake
open Lake DSL

require aeneas from "../../.aeneas-lean"
require hpack_verification from "../../../hpack-grpc/lean"

package hpackSourceProofs where
  packagesDir := "../../.aeneas-lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

lean_lib HpackRust where
  roots := #[`HpackRust.Funs]
  globs := #[.one `HpackRust.TypesExternal, .one `HpackRust.Types,
    .one `HpackRust.FunsExternal, .one `HpackRust.Funs]
@[default_target] lean_lib Proofs
