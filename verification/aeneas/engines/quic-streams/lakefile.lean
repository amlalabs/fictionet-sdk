import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas/backends/lean"

package quicStreamProofs where
  packagesDir := "/home/souvik/tools/aeneas/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

lean_lib QuicStreams
lean_lib Spec
@[default_target] lean_lib Proofs
