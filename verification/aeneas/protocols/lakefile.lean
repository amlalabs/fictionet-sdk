import Lake
open Lake DSL

-- `../.aeneas-lean` is a link to the Lean backend of Aeneas
-- (`~/tools/aeneas/backends/lean`), built. Its packages are used as they are.
require aeneas from "../.aeneas-lean"

package protocolProofs where
  packagesDir := "../.aeneas-lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

-- What `translate.sh` writes, unedited.
lean_lib FictionetProtocols
lean_lib Feed
lean_lib PrefixInt
lean_lib QuicVarint
@[default_target] lean_lib Proofs
