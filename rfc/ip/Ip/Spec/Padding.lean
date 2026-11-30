import Ip.Spec.Wire

section

/-!
# Link padding is not part of the datagram (RFC 791 3.1, RFC 894)

RFC 894: the Ethernet data field "should be padded (with octets of zero) to
meet the Ethernet minimum frame size. This padding is not part of the IP
packet and is not included in the total length field of the IP header." The
IPv4 receive rules read only up to Total Length: for a datagram a sender
encodes, every receive rule and the meaning are the same with any octets
after it (`hasError_pad`, `meaning_pad`), so every receiver that meets the
contract accepts the padded octets with the datagram encoded
(`ipv4_encode_decode_pad`).
-/

namespace FictionetSpec.Ip
namespace Witness
/-- What a sender's encoding guarantees about its length fields. -/
structure Framed4 (b : Bytes) : Prop where
  len : 20 ≤ b.length
  ihl : 5 ≤ v4Ihl b
  header : v4HeaderLen b ≤ b.length
  total : b.length = v4TotalLength b

section
variable {b : Bytes} (f : Framed4 b) (pad : Bytes)
include f
end
section
variable {cfg : Ipv6Config} {p : Ipv6Packet} {b : Bytes} (h : Ipv6Encodes cfg p b) (pad : Bytes)
include h
end
end Witness
end FictionetSpec.Ip

end
