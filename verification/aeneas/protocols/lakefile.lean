import Lake
open Lake DSL

-- The Lean backend of Aeneas, built, used as it is (as in verification/aeneas/core).
-- (`~/tools/aeneas/backends/lean`), built. Its packages are used as they are.
require aeneas from "/home/souvik/tools/aeneas/backends/lean"

package protocolProofs where
  packagesDir := "/home/souvik/tools/aeneas/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

-- What `translate.sh` writes, unedited.
lean_lib FictionetProtocols
lean_lib Feed
lean_lib PrefixInt
lean_lib QuicVarint
@[default_target] lean_lib Proofs
