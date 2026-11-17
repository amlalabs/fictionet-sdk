import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"
require wirePrelude from "../../../../codec/verification/prelude"

package protoMptcpSpec where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"

@[default_target] lean_lib MptcpProtoSpec where
  roots := #[`MptcpProtoSpec, `MptcpProtoSpec.Encode]
