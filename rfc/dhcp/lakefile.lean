import Lake
open Lake DSL

require wirePrelude from "../../codec/verification/prelude"

package protoDhcpSpec
-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoDhcpSpecModules where
  roots := #[
    `DhcpProtoSpec,
    `DhcpBehavior,
    `DhcpWork,
    `DhcpObserved,
    `DhcpClientProofs,
    `DhcpServerProofs,
    `DhcpWireProofs,
    `DhcpRun,
    `DhcpServerRun,
    `DhcpDecodeExact,
    `DhcpClientImpl,
    `DhcpClientLiveness,
    `DhcpLiveRun,
    `DhcpServerImplCounter,
    `DhcpServerImpl,
    `DhcpSpecTests,
    `DhcpAuditClaudeWitnesses]

/- Part 4 of the protocol spec: behavior across messages (RFC 2131 §3,
§4.3, §4.4 and Figure 5). -/

/-- Named departures of deployed implementations (`OBSERVED.md`). The
protocol spec does not import it. -/

lean_lib HostDefaults

/- Proofs about the client rules by themselves: never stuck, doing nothing
fails, a usable DHCPACK binds, expiry ends use. -/

/- Proofs about the server rules by themselves: never stuck, doing nothing
fails. -/

/- Proofs about the wire format by themselves: the decoder that meets its
contract, a conforming encoding read back, one meaning. -/

/- A concrete client run of the full configuration procedure that meets every
client rule. -/

/- A server that offers and acknowledges in that run, meeting every server
rule. -/

/- The decoder accepts exactly what the format rules allow: the converse of
`decode_error_violates`. -/

/- A total client meets `ClientImplOk`: a correct first step on every random
source, and a correct answer to every event some correct step answers. -/

/- Client liveness over infinite runs whose clock advances: retransmit by
the backoff deadline, renew by T1, rebind by T2, stop by expiry, restart
after INIT. -/

/- An infinite client run that meets every rule, whose clock advances, and in
which the premise of each liveness theorem holds. -/

/- Counterexamples to `ServerImplOk` as first stated. -/

/- A total server meets `ServerImplOk`: it decides on the request without
its ignored fields and answers whenever an answer meets every rule. -/

/- Positive and negative witnesses for every Critical and Moderate RFC spec audit fix. -/

/- Negative and positive witnesses under the exact Claude Audit-3 counterexample names. -/
