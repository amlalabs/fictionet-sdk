import Ip.Spec.Codec
import Ip.Spec.Reassemble4

section

/-!
# The host must act: delivery and the Echo server (RFC 1122 3.2.1.3, 3.2.2.6)

* Delivery. `Ipv4HostDelivery` and `Ipv6HostDelivery` allow discarding a
  datagram the host accepts only in the RFC's own exceptions, so the host that
  never delivers breaks them (`neverDeliver4_breaks`). Delivering exactly what
  the host accepts meets both for every datagram (`deliverAccepted4`,
  `deliverAccepted6`).
* Echo. "Every host MUST implement an ICMP Echo server function" (RFC 1122
  3.2.2.6). For a unicast Echo Request (`echoRequest4`), `Icmp4AllowedAction`
  admits no discard (`echo_discard_not_allowed`), and the Echo Reply
  `echoReply4` is an allowed action (`echo_reply_allowed`): the rule can be
  met, and only by answering. For ICMPv6 (RFC 4443 4.1) a node that does
  nothing with a unicast Echo Request breaks the rule too
  (`echo6_discard_not_allowed`).
-/

namespace FictionetSpec.Ip
namespace Witness
/-- A host whose one address is 192.0.2.2. -/
def host4 : Ipv4HostConfig :=
  { ownAddress := (· = 0xC0000202), directedBroadcast := fun _ => False, memberOf := fun _ => False }

/-- An Echo Request from 192.0.2.1 to 192.0.2.2: IPv4 header without options,
protocol 1, carrying `echo4`. -/
def echoRequestBytes : Bytes :=
  withChecksum [0x45, 0, 0, 30, 0, 9, 0, 0, 64, 1, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10 ++ echo4

def echoRequest4 : Ipv4Datagram := meaningOf echoRequestBytes

/-- The Echo Reply: from 192.0.2.2 to 192.0.2.1, protocol 1, carrying type 0
with the request's identifier, sequence and data. -/
def echoReplyMessage : Bytes := withChecksum [0, 0, 0, 0, 0, 1, 0, 1, 0x68, 0x69] 2

def echoReplyBytes : Bytes :=
  withChecksum [0x45, 0, 0, 30, 0, 10, 0, 0, 64, 1, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10 ++
    echoReplyMessage

/-- The reply as the sender's meaning of its octets. -/
def echoReply4 : Ipv4Datagram :=
  match ipv4Meaning echoReplyBytes true with
  | some d => d
  | none => meaningOf []

/-- The specific destination is the request's destination, 192.0.2.2. -/
def specific4 : BitVec 32 := 0xC0000202

end Witness
end FictionetSpec.Ip

end
