import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas/backends/lean"

package protocolProofs where
  packagesDir := "/home/souvik/tools/aeneas/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

lean_lib FictionetProtocols
lean_lib Feed
@[default_target] lean_lib QuicVarint
lean_lib HttpProtocols
lean_lib PrefixInt
lean_lib HttpProofs
@[default_target] lean_lib Proofs
