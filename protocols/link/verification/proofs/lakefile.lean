import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require protoLink from ".."
require linkSpec from "../spec"
require codecMeaning from "../../../../codec/verification/meaning"
require codecRecords from "../../../../codec/verification/records"

package linkProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib LinkArpHeader

@[default_target] lean_lib LinkArpDecode

@[default_target] lean_lib LinkWire

@[default_target] lean_lib LinkArpEncode

@[default_target] lean_lib LinkEthTag

@[default_target] lean_lib LinkEthRead

@[default_target] lean_lib LinkEthDecode

@[default_target] lean_lib LinkEthFacts

@[default_target] lean_lib LinkEthEncode

@[default_target] lean_lib LinkEthDerived

@[default_target] lean_lib LinkNdFacts

@[default_target] lean_lib LinkNdOptions
