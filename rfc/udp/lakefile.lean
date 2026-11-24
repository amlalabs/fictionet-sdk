import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require wirePrelude from "../../codec/verification/prelude"
require addressesRoutesSpec from "../../core/verification/address-spec"

package protoUdpSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib UdpTunnelExtSpec
@[default_target] lean_lib UdpProtoSpec

@[default_target] lean_lib UdpProtoWork

/-- Ephemeral port selection (RFC 6056), which the host rules use for a
request to create a receive port that names no port. -/
@[default_target] lean_lib UdpEphemeralSpec

@[default_target] lean_lib UdpHostSpec

/-- Proofs about the wire rules by themselves: one meaning, accept or discard,
the header reads back, what is sent is received. -/
@[default_target] lean_lib UdpWireProofs

/-- Proofs about the host rules by themselves: a host that meets them all,
the do-nothing host that does not, never stuck, and delivery after a bind. -/
@[default_target] lean_lib UdpHostProofs

/-- Proofs about the ephemeral port rules by themselves: every algorithm stays
in the range, what a selection gives, and a selection for every algorithm. -/
@[default_target] lean_lib UdpEphemeralProofs

/-- Round-3 RFC audit positive and negative witnesses for `rfc/udp`. -/
@[default_target] lean_lib UdpAuditR3Witnesses

/-- Cross-model RFC audit positive and negative witnesses (`audit-claude-udp-ip`). -/
@[default_target] lean_lib UdpAuditClaudeWitnesses
