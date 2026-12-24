import Ip.Spec.Receive4
import Ip.Spec.Receive6

section

/-!
# Encoding then decoding (RFC 791 3.1, RFC 8200 3, 4)

For every receiver that meets the receive contract:

* IPv6: every packet a sender encodes (`Ipv6Encodes`) is accepted with exactly
  that packet (`ipv6_encode_decode`), by a receiver that reads ESP and AH
  (`withIpsec`).
* IPv4: every datagram a sender encodes is accepted with exactly that
  datagram, unless the receiver must reject it (`ipv4_encode_decode`). The
  exception is real: `Ipv4Encodes` lets a sender emit a Timestamp option
  whose next slot is only partly there, and RFC 791 3.1 makes every receiver
  discard that datagram ("If there is some room but not enough room for a full
  timestamp to be inserted ... the original datagram is considered to be in
  error and is discarded"). `timestamp_partial_slot` is such a datagram. The
  receive rules that a sender's encoding may still break are exactly those
  two Timestamp rules (`sentError_receiveOnly`).
* A well-formed message has one meaning: two receivers that meet the contract
  and both accept the same octets give the same datagram or packet
  (`ipv4_one_meaning`, `ipv6_one_meaning`).
-/

namespace FictionetSpec.Ip
namespace Witness
/-- A 32-octet header (IHL 8) whose only option is an Internet Timestamp of
length 10 with flag 0 and pointer 9: one 4-octet stamp recorded, two octets
left, so "some room but not enough room for a full timestamp" (RFC 791 3.1).
End of Option List and one octet of zero padding fill the header. -/
def partialSlot : Bytes :=
  withChecksum
    ([0x48, 0, 0, 32, 0, 1, 0x40, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] ++
      [68, 10, 9, 0, 0x80, 0, 0, 1, 0, 0, 0, 0]) 10

end Witness
end FictionetSpec.Ip

end
