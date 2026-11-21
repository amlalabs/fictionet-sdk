import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoPrefixIntSpec from "../../../rfc/prefix-int"

package protoPrefixInt where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoPrefixInt
@[default_target] lean_lib SpecFacts
@[default_target] lean_lib Refines
@[default_target] lean_lib PrefixIntWork where
  roots := #[`Refines.Work]
