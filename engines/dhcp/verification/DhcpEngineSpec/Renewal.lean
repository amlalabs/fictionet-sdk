import DhcpEngineSpec

namespace DhcpEngineSpec.Renewal

/-- The former renewal rule retained the acquisition clock. -/
def formerBeginRenewal (c : ClientConfig) (r : Entropy) (s : ClientState)
    (l : Lease) : ClientState :=
  let n := newTransaction c r { s with phase := .renewing }
  scheduleRenewal (emitClient c n (.renew l)) l.t2

/-- RFC 2131 section 2 Table 1 and section 4.4.5: renewal starts its own
elapsed-seconds clock, regardless of when acquisition began. -/
theorem renewal_starts_clock (c : ClientConfig) (r : Entropy) (s : ClientState)
    (l : Lease) :
    (beginRenewal c r s l false).startedAt = s.now ∧
    (clientMessage c (newTransaction c r { s with
      phase := .renewing, startedAt := s.now }) (.renew l)).secs = 0 := by
  simp [beginRenewal, newTransaction, scheduleRenewal, emitClient,
    clientMessage, elapsedSeconds]

/-- Entering REBINDING continues the renewal process rather than
starting the initialization clock again (RFC 2131 section 4.4.5). -/
theorem rebinding_keeps_clock (c : ClientConfig) (r : Entropy) (s : ClientState)
    (l : Lease) (phase : s.phase = .renewing) :
    (beginRenewal c r s l true).startedAt = s.startedAt := by
  simp [beginRenewal, phase, newTransaction, scheduleRenewal, emitClient]

/-- The old first request counted the preceding thirty minutes of BOUND
time as renewal time, even though renewal had just begun. -/
theorem former_renewal_seconds (c : ClientConfig) (r : Entropy) (l : Lease) :
    (clientMessage c (newTransaction c r
      ({ now := 1800000, startedAt := 0, phase := .renewing } : ClientState))
      (.renew l)).secs = 1800 := by
  simp [clientMessage, newTransaction, elapsedSeconds]

/-- No protocol-conforming engine may emit the old request when its
renewal process starts. This uses the full protocol step contract. -/
theorem former_renewal_rejected (htype : UInt8) (hw : Dhcp.Bytes)
    (known : Option Dhcp.IPv4) (s t : Dhcp.ClientState) (e : Dhcp.ClientEvent)
    (addr server : Dhcp.IPv4) (m : Dhcp.Message) (b : Dhcp.Bytes) (d : Dhcp.Dest)
    (clock : t.processStartedAt = e.time) (seconds : m.secs = 1800) :
    ¬ Dhcp.ClientStepOk htype hw known s e t
      [(.requestRenewing addr server, m, b, d)] := by
  intro ok
  have elapsed := (ok.2.2.2.2 (.requestRenewing addr server, m, b, d)
    (List.mem_singleton_self _)).2.2.2.2.2.2
  simp only [clock, seconds, Nat.sub_self] at elapsed
  change (1800 : UInt16) = 0 ∨ 1800 = 0 at elapsed
  rcases elapsed with h | h <;> contradiction

#print axioms renewal_starts_clock
#print axioms rebinding_keeps_clock
#print axioms former_renewal_seconds
#print axioms former_renewal_rejected

end DhcpEngineSpec.Renewal
