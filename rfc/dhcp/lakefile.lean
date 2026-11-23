import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require wirePrelude from "../../codec/verification/prelude"

package protoDhcpSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib DhcpProtoSpec

/-- Part 4 of the protocol spec: behavior across messages (RFC 2131 §3,
§4.3, §4.4 and Figure 5). -/
@[default_target] lean_lib DhcpBehavior

@[default_target] lean_lib DhcpWork

/-- Named departures of deployed implementations (`OBSERVED.md`). The
protocol spec does not import it. -/
@[default_target] lean_lib DhcpObserved

lean_lib HostDefaults

/-- Proofs about the client rules by themselves: never stuck, doing nothing
fails, a usable DHCPACK binds, expiry ends use. -/
@[default_target] lean_lib DhcpClientProofs

/-- Proofs about the server rules by themselves: never stuck, doing nothing
fails. -/
@[default_target] lean_lib DhcpServerProofs

/-- Proofs about the wire format by themselves: the decoder that meets its
contract, a conforming encoding read back, one meaning. -/
@[default_target] lean_lib DhcpWireProofs


/-- A concrete client run of the full configuration procedure that meets every
client rule. -/
@[default_target] lean_lib DhcpRun

/-- A server that offers and acknowledges in that run, meeting every server
rule. -/
@[default_target] lean_lib DhcpServerRun

/-- The decoder accepts exactly what the format rules allow: the converse of
`decode_error_violates`. -/
@[default_target] lean_lib DhcpDecodeExact

/-- A total client meets `ClientImplOk`: a correct first step on every random
source, and a correct answer to every event some correct step answers. -/
@[default_target] lean_lib DhcpClientImpl

/-- Client liveness over infinite runs whose clock advances: retransmit by
the backoff deadline, renew by T1, rebind by T2, stop by expiry, restart
after INIT. -/
@[default_target] lean_lib DhcpClientLiveness

/-- An infinite client run that meets every rule, whose clock advances, and in
which the premise of each liveness theorem holds. -/
@[default_target] lean_lib DhcpLiveRun

/-- Counterexamples to `ServerImplOk` as first stated. -/
@[default_target] lean_lib DhcpServerImplCounter

/-- A total server meets `ServerImplOk`: it decides on the request without
its ignored fields and answers whenever an answer meets every rule. -/
@[default_target] lean_lib DhcpServerImpl

/-- Positive and negative witnesses for every Critical and Moderate RFC spec audit fix. -/
@[default_target] lean_lib DhcpSpecTests

/-- Negative and positive witnesses under the exact Claude Audit-3 counterexample names. -/
@[default_target] lean_lib DhcpAuditClaudeWitnesses
