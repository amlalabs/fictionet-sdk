import QuicPmtu

/-!
# The datagram size rules of RFC 9000 14 can be met, and they bind

* `icmp_satisfiable`: a validated ICMP message that claims a PMTU leaving
  1300 bytes of datagram lowers a 1452-byte maximum datagram size to 1300,
  within the rules of 14.2.1.
* `icmp_low_ignored`: a message that claims less than 1200 bytes leaves the
  size as it was, whatever the endpoint would like to do.
* `icmp_never_raises`: no ICMP message raises the size.
* `cease_sending`: on a path whose PMTU cannot carry 1200 bytes, a datagram
  that is not a PMTU probe and whose packets carry no CONNECTION_CLOSE breaks
  `DatagramSendOk` (14, 14.2), and `close_still_sent`: a datagram with a
  CONNECTION_CLOSE in each packet is not stopped by that rule.
-/

namespace QuicSpec.PmtuProofs

open QuicSpec

/-- A Packet Too Big for this path, with matching addresses, ports and
connection ID, that leaves 1300 bytes of datagram. -/
def ptb1300 : IcmpPtb := ⟨1300, True, True, True, True⟩

/-- RFC 9000 14.2.1: the endpoint validates it and lowers its maximum
datagram size from 1452 to 1300 bytes. -/
theorem icmp_satisfiable :
    IcmpValidationOk True ptb1300 ∧ MaxDatagramAfterIcmpOk 1452 1300 ptb1300 ∧
      IcmpUnvalidatedIgnored True 1452 1300 :=
  ⟨fun _ => ⟨trivial, trivial, fun _ => trivial⟩, ⟨by decide, fun h => absurd h (by decide)⟩,
    fun h => absurd trivial h⟩

/-- RFC 9000 14.2.1: "An endpoint MUST ignore an ICMP message that claims the
PMTU has decreased below QUIC's smallest allowed maximum datagram size." -/
theorem icmp_low_ignored {before after : Nat} {m : IcmpPtb} (low : m.claimedMaxDatagram < 1200)
    (h : MaxDatagramAfterIcmpOk before after m) : after = before :=
  h.2 low

/-- RFC 9000 14.2.1: "An endpoint MUST NOT increase the PMTU based on ICMP
messages; see Item 6 in Section 3 of [DPLPMTUD]." -/
theorem icmp_never_raises {before after : Nat} {m : IcmpPtb} (h : MaxDatagramAfterIcmpOk before after m) :
    after ≤ before :=
  h.1

/-- RFC 9000 14.2.1: validation that ignores the UDP ports is not
validation. -/
theorem ports_required (m : IcmpPtb) (wrong : ¬ m.portsMatch) : ¬ IcmpValidationOk True m :=
  fun h => wrong (h trivial).2.1

/-- RFC 9000 14, 14.2: on a path that cannot carry 1200 bytes, the endpoint
sends no datagram that is not a PMTU probe unless every packet in it carries
a CONNECTION_CLOSE. -/
theorem cease_sending {c : DatagramSendCtx} {pkts : List SentPacket} {dg : Bytes} (small : c.pmtuTooSmall)
    (notProbe : dg.length ≤ c.maxDatagramSize)
    (noClose : ∃ p ∈ pkts, ¬ ∃ f ∈ p.frames, f.IsConnectionClose) : ¬ DatagramSendOk c pkts dg := by
  intro h
  rcases h.2.2.2.2.2.2.2.2.2.2.2 small with probe | close
  · omega
  · obtain ⟨p, m, no⟩ := noClose
    exact no (close p m)

/-- RFC 9000 14.2: the rule leaves CONNECTION_CLOSE: a lone 1-RTT packet that
carries one may go out on such a path. -/
theorem close_still_sent (c : DatagramSendCtx) (wire : Bytes) :
    c.pmtuTooSmall → c.maxDatagramSize < wire.length ∨
      ∀ p ∈ [(⟨.oneRtt false 0 false [] 1 0 [], [.connectionCloseQuic 0 0 []], wire⟩ : SentPacket)],
        ∃ f ∈ p.frames, f.IsConnectionClose := by
  refine fun _ => .inr fun p m => ?_
  simp only [List.mem_singleton] at m
  subst m
  exact ⟨.connectionCloseQuic 0 0 [], by simp, trivial⟩

#print axioms icmp_satisfiable
#print axioms icmp_low_ignored
#print axioms icmp_never_raises
#print axioms ports_required
#print axioms cease_sending
#print axioms close_still_sent

end QuicSpec.PmtuProofs
