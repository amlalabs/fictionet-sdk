import Lake
open Lake DSL

require aeneas from "../.aeneas-lean"

package containerProofs where
  packagesDir := "../.aeneas-lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

lean_lib SeqGenerated where
  roots := #[`Seq]
  globs := #[.one `Seq]
lean_lib TableFifo where
  roots := #[`TableFifo.Funs]
  globs := #[.submodules `TableFifo]
lean_lib TableFifoProofs
lean_lib GrownSeq
lean_lib GrownSeqProofs
@[default_target] lean_lib Proofs
