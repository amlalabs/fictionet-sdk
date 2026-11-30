

section

/-!
# UDP zero-checksum tunnels: the tunnel protocol's own requirements (optional)

RFC 6936 section 5 states requirements on protocols and tunnel
encapsulations that use a zero UDP checksum over IPv6: "This section is an
applicability statement that identifies requirements and recommendations for
protocols and tunnel encapsulations that are transported over an IPv6
transport flow (e.g., a tunnel) that does not perform a UDP checksum
calculation to verify the integrity at the transport endpoints". They bind the tunnel protocol and its
deployment (its corruption rate, its own integrity checks, keepalives,
fallback), not UDP: each rule here is a proposition over a
`TunnelAssessment`, a description of a tunnel protocol, and over no
datagram, octet, address or port.

The UDP spec (`UdpProtoSpec`) takes them as given: whoever enables a tunnel
mode supplies the proof for that tunnel protocol (`TunnelMode.requirements`).
The SDK has no tunnel protocol that uses zero UDP checksums, so these rules
are listed as optional, not implemented; they belong to the package of a
tunnel protocol that enables zero-checksum mode, once one exists.
-/

namespace Udp

/-! ## Tunnel application contract (RFC 6936 section 5)

These are facts about a particular tunnel protocol and its deployment,
supplied by that protocol's specification, not decisions made by UDP.
In particular, the RFC does not define a numerical meaning of a
significant increase in corruption. A proof about UDP is conditional on
this assessment, just as it is conditional on the IP-layer addresses.
No statement here establishes these facts about an implementation.
-/

/-- The two payload kinds for a tunnel; non-tunnel applications cannot
enable the exception in RFC 8200 8.1. RFC 6936 section 5 distinguishes
IP packets (item 3) from non-IP packets (item 5). -/
inductive TunnelPayload where
  | ip
  | nonIp
  deriving DecidableEq

/-- Application/deployment facts required by RFC 6936 section 5,
items 3 through 5. Each fact must be justified by the identified
tunnel's own specification and deployment assessment. They must not be
chosen after observing a UDP outcome to justify it. -/
structure TunnelAssessment where
  protocol : String
  payload : TunnelPayload
  significantCorruptionIncreaseCanOccur : Bool
  /-- For IP, additional protection beyond reliance on the inner packet;
  for non-IP, a CRC or other integrity mechanism, including one already
  present in the payload (RFC 6936 section 5, items 3 and 5). -/
  additionalIntegrityVerification : Bool
  nonIpDesignedForUnprotectedDelivery : Bool
  headerCorruptionAccumulatesIncorrectState : Bool
  /-- The protocol has control feedback (RFC 6936 section 5, items 6
  and 7). -/
  controlFeedback : Bool
  /-- The protocol can fall back to UDP with a calculated checksum
  (RFC 6936 section 5, item 7; RFC 8085 3.4.1). -/
  canFallBackToChecksum : Bool
  /-- Its keepalive messages include datagrams with a zero checksum
  (RFC 6936 section 5, items 6 and 7). -/
  keepalivesWithZeroChecksum : Bool
  /-- Its keepalive messages include datagrams with a calculated checksum
  (RFC 6936 section 5, item 7). -/
  keepalivesWithChecksum : Bool
  /-- The application may be deployed in the general Internet (RFC 8085
  3.4.1). -/
  deployedInGeneralInternet : Bool

/-- The mandatory application conditions for tunnel zero-checksum use.
* RFC 6936 section 5, item 4: "MUST be designed so that corruption of any
  header information does not result in accumulation of incorrect state".
* Item 3: an IP tunnel "MAY rely on the inner packet integrity checks,
  provided that the tunnel protocol will not significantly increase the
  rate of corruption"; if it can, it "MUST provide an additional integrity
  verification mechanism".
* Item 5: a non-IP payload "MUST have a CRC or other mechanism for
  checking packet integrity, unless the non-IP packet is specifically
  designed for transmission over a lower layer that does not provide a
  packet integrity guarantee" (RFC 6936 section 5, item 5).
* RFC 8085 3.4.1: "applications that may be deployed in the general
  Internet MUST provide a mechanism to safely fall back to using a
  checksum".
The truth of the assessment remains an explicit higher-layer obligation. -/
def TunnelRequirements (t : TunnelAssessment) : Prop :=
  t.headerCorruptionAccumulatesIncorrectState = false ∧
  (t.deployedInGeneralInternet = true → t.canFallBackToChecksum = true) ∧
  match t.payload with
  | .ip => t.significantCorruptionIncreaseCanOccur = true →
      t.additionalIntegrityVerification = true
  | .nonIp => t.additionalIntegrityVerification = true ∨
      t.nonIpDesignedForUnprotectedDelivery = true

/-- The recommendations for tunnel zero-checksum use.
* RFC 6936 section 5, item 2: "An integrity mechanism is always
  RECOMMENDED at the transported protocol layer".
* Item 6: with control feedback, "transported protocols SHOULD send
  keepalive messages with a zero UDP checksum".
* Item 7: where the protocol can fall back to a calculated checksum,
  "keepalive messages SHOULD include both UDP datagrams with a checksum
  and datagrams with a zero UDP checksum". -/
def TunnelRecommendations (t : TunnelAssessment) : Prop :=
  t.additionalIntegrityVerification = true ∧
  (t.controlFeedback = true → t.keepalivesWithZeroChecksum = true) ∧
  (t.controlFeedback = true → t.canFallBackToChecksum = true →
    t.keepalivesWithZeroChecksum = true ∧ t.keepalivesWithChecksum = true)

end Udp

end
