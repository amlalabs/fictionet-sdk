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

/-- RFC 2131 Table 5 permits zero when the process duration cannot be
represented in the sixteen-bit seconds field. -/
theorem overflow_seconds_zero (s : ClientState)
    (overflow : 65535 < (s.now - s.startedAt) / 1000) :
    elapsedSeconds s = 0 := by
  simp [elapsedSeconds, Nat.not_le_of_lt overflow]

/-- Saturation invented an elapsed value different from the true
duration. Keep its first overflow case as a concrete counterexample. -/
def formerElapsedSeconds (s : ClientState) : UInt16 :=
  UInt16.ofNat (min ((s.now - s.startedAt) / 1000) 65535)

theorem former_overflow_seconds :
    formerElapsedSeconds { now := 65536000 } = 65535 ∧
    elapsedSeconds { now := 65536000 } = 0 := by
  decide

theorem former_overflow_rejected (htype : UInt8) (hw : Dhcp.Bytes)
    (known : Option Dhcp.IPv4) (s t : Dhcp.ClientState) (e : Dhcp.ClientEvent)
    (addr server : Dhcp.IPv4) (m : Dhcp.Message) (b : Dhcp.Bytes) (d : Dhcp.Dest)
    (clock : t.processStartedAt = 0) (time : e.time = 65536)
    (seconds : m.secs = 65535) :
    ¬ Dhcp.ClientStepOk htype hw known s e t
      [(.requestRenewing addr server, m, b, d)] := by
  intro ok
  have elapsed := (ok.2.2.2 (.requestRenewing addr server, m, b, d)
    (List.mem_singleton_self _)).2.2.2.2.2.2
  simp only [clock, time, seconds, Nat.sub_zero] at elapsed
  change (65535 : UInt16) = 0 ∨ 65535 = 65536 at elapsed
  rcases elapsed with h | h <;> contradiction

#print axioms overflow_seconds_zero
#print axioms former_overflow_seconds
#print axioms former_overflow_rejected

end DhcpEngineSpec.ClientSemantic
