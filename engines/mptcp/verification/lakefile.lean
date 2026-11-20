import Lake
open Lake DSL

require protoMptcpSpec from "../../../protocols/mptcp/verification/spec"
require protoMptcp from "../../../protocols/mptcp/verification"
require protoTcp from "../../../protocols/tcp/verification"
require protoTcpSpec from "../../../protocols/tcp/verification/spec"
require codecMeaning from "../../../codec/verification/meaning"
require tcpSpec from "../../tcp/verification"
require admissionSpec from "../../../core/verification/admission-spec"

package mptcpProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

-- The engine's choices, limits and interface, over the protocol's rules
-- (MptcpProtoSpec and MptcpEngineSpec.ProtocolRules).
@[default_target] lean_lib MptcpEngineSpec where
  roots := #[`MptcpEngineSpec]

-- Proofs and runs about the connection machine the engine spec defined before
-- 2026-11-20. That machine restated the protocol's rules and is deleted, so
-- these do not build until they are stated against the protocol spec.
@[default_target] lean_lib MptcpEngineSpecProofs where
  roots := #[`MptcpEngineSpec.Satisfiable,
    `MptcpEngineSpec.ExecutionConforms, `MptcpEngineSpec.DeferredJoin,
    `MptcpEngineSpec.RulesHold, `MptcpEngineSpec.CurrentKeys, `MptcpEngineSpec.KeyOwnership,
    `MptcpEngineSpec.Lifecycle, `MptcpEngineSpec.HostKeys,
    `MptcpEngineSpec.RefusalQueue]

-- The earlier local retain and DATA_ACK scan, proved equal to the shared ones
-- they now use. Nothing imports it.
@[default_target] lean_lib MptcpHeldEquivalence

-- Path retirement as it was before it used the shared erasure, and its
-- equivalence with it. Nothing imports it.
@[default_target] lean_lib MptcpRetirementEquivalence

-- The path-id mark as it was before it used the shared Admission.Unused and
-- Admission.advance, and its equivalence with them. Nothing imports it.
@[default_target] lean_lib MptcpIdsEquivalence

-- Where MPTCP's own promotion and wire residue agree with the shared serial
-- arithmetic, and where (the antipode) they do not. Nothing imports it.
@[default_target] lean_lib MptcpSerialEquivalence

@[default_target] lean_lib FictionetEngineMptcp

@[default_target] lean_lib MptcpRustProofs where
  globs := #[.submodules `MptcpRustProofs]
