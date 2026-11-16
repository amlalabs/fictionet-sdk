import Lake
open Lake DSL

require protoMptcpSpec from "../../../protocols/mptcp/verification/spec"

package mptcpProofs

@[default_target] lean_lib MptcpEngineSpec
