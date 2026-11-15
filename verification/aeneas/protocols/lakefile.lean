import Lake
open Lake DSL

-- The Lean backend of Aeneas, built, used as it is (as in verification/aeneas/core).
require aeneas from "/home/souvik/tools/aeneas/backends/lean"

package protocolProofs where
  packagesDir := "/home/souvik/tools/aeneas/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

-- What `translate.sh` writes, unedited.
lean_lib FictionetProtocols
lean_lib Feed
lean_lib PrefixInt
lean_lib QuicVarint
lean_lib SshProtocols
@[default_target] lean_lib Proofs
@[default_target] lean_lib SshProofs
@[default_target] lean_lib SshCuts
