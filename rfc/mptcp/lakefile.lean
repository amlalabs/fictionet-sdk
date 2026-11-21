import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require wirePrelude from "../../../../codec/verification/prelude"

package protoMptcpSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib MptcpProtoSpec where
  roots := #[`MptcpProtoSpec, `MptcpProtoSpec.Encode, `MptcpProtoSpec.EngineWire]

@[default_target] lean_lib MptcpProtocolRules
