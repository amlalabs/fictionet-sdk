import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas/backends/lean"

package protocolProofs where
  packagesDir := "/home/souvik/tools/aeneas/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

lean_lib FictionetProtocols
lean_lib Feed
lean_lib PrefixInt
lean_lib QuicVarint
lean_lib QuicRules
lean_lib QpackRules
lean_lib PacketNumber
lean_lib QpackTable
@[default_target] lean_lib Proofs
