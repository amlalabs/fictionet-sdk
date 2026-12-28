import TcpProtoSpec.Endpoint.RetryClocks

namespace TcpProtoSpec

variable {Message : Type}

/- RFC 6298 §5, verbatim:

  An implementation MUST manage the retransmission timer(s) in such a
  way that a segment is never retransmitted too early, i.e., less than
  one RTO after the previous transmission of that segment.
-/

/- RFC 9293 §3.8.3, verbatim:

  (a)  There are two thresholds R1 and R2 measuring the amount of
       retransmission that has occurred for the same segment.  R1 and
       R2 might be measured in time units or as a count of
       retransmissions (with the current RTO and corresponding backoffs
       as a conversion factor, if needed).
-/

/-- The retransmission timer runs out no sooner than one RTO after the last
transmission of the earliest outstanding octet, the one it retransmits
(RFC 6298 §5). A segment that the layer below put off has no previous
transmission, so the sentence says nothing of it. -/
def ExpiryAfterSend (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) (t : Nat) : Prop :=
  ∀ y t0 r0, earliestOutstanding a (proj tr) = some y → lastSend p a tr y = some (t0, r0) →
    (t0 : Rat) + r0 ≤ (t : Rat)

/-- The timeouts of a data segment that count to R1 and R2 take the time of
their backoffs. This is our reading of RFC 9293 §3.8.3 (a): R1 and R2 "might
be measured in time units or as a count of retransmissions (with the current
RTO and corresponding backoffs as a conversion factor, if needed)". The RFC
says "might" and "if needed" and names no bound. As Linux does in
`retransmits_timed_out`, the count is converted with the smallest RTO
(`RtoProfile.floor`). The time of the first timeout is left out: RFC 6298 §5
(5.3) restarts the timer only for an ACK of new data, so an ACK that opens the
window may start the count again and leave the timer running. For a segment
that went, `ExpiryAfterSend` still bounds that timeout, from its last
transmission. A host that takes the end of its pause after an ECN-Echo for the
first timeout of a segment that was put off is allowed by both rules here. Only
`TimerManagedOk` refuses it, and no proved statement reads `TimerManagedOk`.
Linux converts neither the count of a SYN nor that of the probes of a closed
window. -/
def TimeoutCountTakesTime (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) (t : Nat) : Prop :=
  ∀ y since, (sndState a (proj tr)).synAcked = true → zeroWindowRegime a (proj tr) = false →
    earliestRtoPosition a tr = some y → rtoStallSince a tr y = some since →
    (since : Rat) + rtoBackoffFrom p p.floor (retransmissionTimeouts a tr y + 1) ≤ (t : Rat) + p.floor

/-- No timeout comes too early. -/
def TimerExpiryOk (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .timerExpired t => ExpiryAfterSend p a pe.1 t ∧ TimeoutCountTakesTime p a pe.1 t
    | _ => True

end TcpProtoSpec
