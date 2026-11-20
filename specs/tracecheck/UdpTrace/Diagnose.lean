import UdpTrace.Relation

/-!
# Which rule a rejected UDP datagram breaks

A rejection proves the negation of a relation of `UdpTrace.Relation`. To
classify it, these functions list what fails, each computed by deciding the
spec's own proposition. They are reports only: the verdicts are the theorems
about the relations.
-/

namespace UdpTrace
open Udp

/-- Why octets are not an encoding of the datagram they carry. -/
inductive SendClause where
  /-- Fewer than eight octets: no header (RFC 768 Format). -/
  | noHeader
  /-- Header plus data do not fit the 16-bit Length (RFC 768). -/
  | tooLong
  /-- The octets are not the header followed by exactly Length minus eight
  data octets, with Length the octet count (RFC 768 Fields): `length` is
  the Length field, `octets` the octets present. -/
  | lengthField (length octets : Nat)
  /-- The Checksum field is neither the transmitted computed checksum
  (`expected`) nor an omitted zero the application may choose (RFC 768,
  RFC 1122 4.1.3.4, RFC 8200 8.1). -/
  | checksum (field expected : Nat)
deriving DecidableEq, Repr

/-- The Checksum field a sender must write for these octets. -/
def expectedChecksum (addrs : IpAddrs) (b : Bytes) (h : Header) : Nat :=
  transmittedChecksum (computedChecksum (sendCtx addrs false).checksumAddrs (layout (datagramOf b h) 0))

def sendFailures (addrs : IpAddrs) (b : Bytes) : List SendClause :=
  match parseHeader b with
  | none => [.noHeader]
  | some h =>
    let d := datagramOf b h
    (if headerLen + d.data.length ≤ maxLength then [] else [.tooLong]) ++
    (if h.length = b.length ∧ headerLen ≤ h.length then [] else [.lengthField h.length b.length]) ++
    (if h.checksum = expectedChecksum addrs b h ∨ (h.checksum = noChecksum ∧
        decide (MayOmitChecksum (sendCtx addrs true) h.srcPort h.dstPort) = true) then []
      else [.checksum h.checksum (expectedChecksum addrs b h)])

/-- Every rejection reason the receive rules allow for `b`, in the order the
spec lists them. -/
def recvReasons (addrs : IpAddrs) (b : Bytes) : List RecvError :=
  [RecvError.truncatedHeader, .lengthBelowMinimum, .lengthExceedsPayload, .checksumMismatch,
    .zeroChecksumIPv6, .zeroChecksumAddresses, .noChecksumRefused, .invalidSource].filter
    (fun e => decide (RejectAllowed (recvCtx addrs) b e))

end UdpTrace
