import Lake
open Lake DSL

require aeneas from "../../../../../../../../tools/aeneas/backends/lean"
require hpack_verification from "../../../hpack-grpc/lean"

package hpackSourceProofs where
  packagesDir := "../../../../../../../../tools/aeneas/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

lean_lib HpackRust where
  roots := #[`HpackRust.Funs]
@[default_target] lean_lib Proofs
