import Quic.Spec.PacketRules

section

/-!
# ICMP messages and the maximum datagram size (RFC 9000 14.2.1)

What an endpoint may do with its maximum datagram size on a path when an
ICMP message (an IPv6 Packet Too Big, or the IPv4 equivalent) claims a
smaller PMTU, and what validating such a message must include. The sending
rule that uses the maximum datagram size (cease sending when the path
cannot carry 1200 bytes, RFC 9000 14.2) is in `DatagramSendOk`; the IP-layer
rule against fragmentation (RFC 9000 14) is `IpSendOk` in QuicNoFragment.lean.
-/

namespace QuicSpec

/- RFC 9000 §14.2, verbatim:

   The PMTU is the maximum size of the entire IP packet, including the
   IP header, UDP header, and UDP payload.  The UDP payload includes one
   or more QUIC packet headers and protected payloads.  The PMTU can
   depend on path characteristics and can therefore change over time.
   The largest UDP payload an endpoint sends at any given time is
   referred to as the endpoint's maximum datagram size.
-/
/- RFC 9000 §14.2.1, verbatim:

   PMTUD [RFC1191] [RFC8201] relies on reception of ICMP messages (that
   is, IPv6 Packet Too Big (PTB) messages) that indicate when an IP
   packet is dropped because it is larger than the local router MTU.
   DPLPMTUD can also optionally use these messages.
-/
/-- An ICMP message about a packet this endpoint sent on the path, as QUIC
reads it. -/
structure IcmpPtb where
  /-- The maximum datagram size the PMTU the message claims leaves: that
  PMTU less the IP and UDP headers (14.2: "The PMTU is the maximum size of
  the entire IP packet, including the IP header, UDP header, and UDP
  payload"). -/
  claimedMaxDatagram : Nat
  /-- The IP addresses of the quoted packet are those of the path. -/
  addressesMatch : Prop
  /-- The UDP ports of the quoted packet are those of the path. -/
  portsMatch : Prop
  /-- The quoted packet holds a connection ID QUIC can read ("when
  possible"). -/
  cidQuoted : Prop
  /-- That connection ID belongs to an active QUIC session. -/
  cidActive : Prop

/- RFC 9000 §14.2.1, verbatim:

   QUIC endpoints using PMTUD SHOULD validate ICMP messages to protect
   from packet injection as specified in [RFC8201] and Section 5.2 of
   [RFC8085].  This validation SHOULD use the quoted packet supplied in
   the payload of an ICMP message to associate the message with a
   corresponding transport connection (see Section 4.6.1 of [DPLPMTUD]).
   ICMP message validation MUST include matching IP addresses and UDP
   ports [RFC8085] and, when possible, connection IDs to an active QUIC
   session.  The endpoint SHOULD ignore all ICMP messages that fail
   validation.
-/
/-- 14.2.1: a message the endpoint counts as validated matched the path's IP
addresses and UDP ports and, when the quoted packet shows one, a connection
ID of an active session: "ICMP message validation MUST include matching IP
addresses and UDP ports [RFC8085] and, when possible, connection IDs to an
active QUIC session." -/
def IcmpValidationOk (validated : Prop) (m : IcmpPtb) : Prop :=
  validated → m.addressesMatch ∧ m.portsMatch ∧ (m.cidQuoted → m.cidActive)

/- RFC 9000 §14.2.1, verbatim:

   An endpoint MUST ignore an ICMP message that claims the PMTU has
   decreased below QUIC's smallest allowed maximum datagram size.
-/
/- RFC 9000 §14.2.1, verbatim:

   An endpoint MUST NOT increase the PMTU based on ICMP messages; see
   Item 6 in Section 3 of [DPLPMTUD].  Any reduction in QUIC's maximum
   datagram size in response to ICMP messages MAY be provisional until
   QUIC's loss detection algorithm determines that the quoted packet has
   actually been lost.
-/
/-- 14.2.1: the maximum datagram size of the path before (`before`) and
after (`after`) the endpoint processes ICMP message `m`.
* "An endpoint MUST ignore an ICMP message that claims the PMTU has
  decreased below QUIC's smallest allowed maximum datagram size": such a
  message leaves the size as it was.
* "An endpoint MUST NOT increase the PMTU based on ICMP messages": the size
  never grows on one.
A reduction is allowed ("MAY be provisional"), down to the claimed size or
any size at or above 1200. -/
def MaxDatagramAfterIcmpOk (before after : Nat) (m : IcmpPtb) : Prop :=
  after ≤ before ∧ (m.claimedMaxDatagram < 1200 → after = before)

/- RFC 9000 §14.2.1, verbatim:

   The endpoint SHOULD ignore all ICMP messages that fail validation.
-/
/-- 14.2.1 (SHOULD): a message that fails validation leaves the size as it
was. -/
def IcmpUnvalidatedIgnored (validated : Prop) (before after : Nat) : Prop :=
  ¬ validated → after = before

end QuicSpec

end
