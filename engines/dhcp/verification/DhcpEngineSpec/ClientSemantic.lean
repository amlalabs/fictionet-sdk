import DhcpEngineSpec

namespace DhcpEngineSpec.ClientSemantic

/-- RFC 2131 section 3.1 step 3: a selecting request copies the seconds
field of the original discovery, including after a same-transaction retry. -/
theorem retry_preserves_discovery_seconds (c : ClientConfig) (r : Entropy)
    (s : ClientState) (phase : s.phase = .selecting)
    (policy : c.retransmissionIdentifiers = .reuse) :
    (retryClient c r s).discoverSecs = s.discoverSecs := by
  simp [retryClient, phase, policy, scheduleRetry, emitClient]

/-- The old retry rule replaced the original discovery seconds with
elapsed time even when the transaction identifier was reused. -/
def formerRetryDiscovery (s : ClientState) : ClientState :=
  { s with discoverSecs := elapsedSeconds s, discoverDestination := 0xffffffff }

theorem former_selection_seconds (c : ClientConfig) (offer : Message) :
    (clientMessage c (formerRetryDiscovery
      ({ now := 4000, startedAt := 0, discoverSecs := 0 } : ClientState))
      (.select offer)).secs = 4 := by
  simp [clientMessage, formerRetryDiscovery, elapsedSeconds]

/-- No conforming selecting request can use the old retry value when
the original discovery carried zero seconds. The predicate is the
protocol's own Table 5 and section 3.1 send contract. -/
theorem former_selection_rejected (htype : UInt8) (hw : Dhcp.Bytes)
    (offer m : Dhcp.Message) (dst : Dhcp.IPv4) (retry : Bool)
    (seconds : m.secs = 4) :
    ¬ Dhcp.ClientSendMust htype hw (.requestSelecting offer 0 dst retry) m := by
  intro ok
  have original := ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [seconds] at original
  contradiction

#print axioms retry_preserves_discovery_seconds
#print axioms former_selection_seconds
#print axioms former_selection_rejected

end DhcpEngineSpec.ClientSemantic
