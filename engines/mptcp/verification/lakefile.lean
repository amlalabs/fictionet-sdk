import Lake
open Lake DSL

require protoMptcpSpec from "../../../protocols/mptcp/verification/spec"
require tcpSpec from "../../tcp/verification"

package mptcpProofs where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"

@[default_target] lean_lib MptcpEngineSpec where
  roots := #[`MptcpEngineSpec, `MptcpEngineSpec.Satisfiable, `MptcpEngineSpec.ExecutionConforms]
