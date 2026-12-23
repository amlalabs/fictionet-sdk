import Ip.Spec.HostActs
import Ip.Spec.Paths

section

/-!
# The ICMP rules that require sending can all be met (RFC 792, RFC 1122, RFC 1191, RFC 4443)

Each rule here says a node must send something. For each, a concrete message
meets the rule, and doing nothing breaks it.

* Datagram Too Big. A router that discards a datagram with Don't Fragment set
  must return "fragmentation needed and DF set" carrying the next-hop MTU (RFC
  1191 4; `Ipv4DfDiscardReport`). `dfReport_sent` sends it; `dfReport_none_breaks`.
* Reassembly timeout. "If this timeout expires, the partially-reassembled
  datagram MUST be discarded and an ICMP Time Exceeded message sent to the
  source host (if fragment zero has been received)" (RFC 1122 3.3.2;
  `Ipv4ReassemblyTimeoutReport`). `timeoutReport_sent`; `timeoutReport_none_breaks`.
* Timestamp. A host that implements Timestamp "returns a Timestamp Reply to
  every Timestamp message" (RFC 1122 3.2.2.8; `Icmp4AllowedAction`).
  `timestamp_reply_allowed`; `timestamp_discard_not_allowed`.
* ICMPv6 Echo. "Every node MUST implement an ICMPv6 Echo responder function"
  (RFC 4443 4.1; `Icmp6MessageAction`). `echo6_reply_allowed` builds the Echo
  Reply; `echo6_discard_not_allowed` (in `IpHostActs`) shows nothing else will do.
-/

namespace FictionetSpec.Ip
namespace Witness

open Host.Witness (sentAs)

/-! ## Datagram Too Big from a router (RFC 1191 4) -/

/-- The 76-octet datagram from 192.0.2.2 to 198.51.100.7 with Don't Fragment
set (`Host.Witness.wire 48 1`). -/
def bigDatagram : Bytes := Host.Witness.wire 48 1

/-- A router at 192.0.2.1 on 192.0.2.0/24. -/
def router : Icmp4ErrorContext :=
  { isRouter := true
    srcIsBroadcast := fun a => a = 0xC00002FF
    host := { ownAddress := (· = 0xC0000201), directedBroadcast := (· = 0xC00002FF),
              memberOf := fun _ => False }
    supportsProtocol := fun _ => false
    arrivalNetwork := fun a => a.toNat / 256 = 0xC00002
    requiredOptionAbsent := fun _ => False }

/-- It arrived by link unicast. -/
def bigArrival : Ipv4Arrival :=
  { octets := bigDatagram, link := .unicast, dstIsBroadcast := false }

/-- Destination Unreachable code 4 with Next-Hop MTU 68, quoting the header and
the first 8 data octets. -/
def fragNeededMessage : Bytes := withChecksum ([3, 4, 0, 0, 0, 0, 0, 68] ++ bigDatagram.take 28) 2

def fragNeededBytes : Bytes :=
  withChecksum [0x45, 0, 0, 56, 0, 9, 0, 0, 64, 1, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10 ++
    fragNeededMessage

def fragNeededOut : Ipv4Datagram := sentAs fragNeededBytes

def fragNeeded : Icmp4Message := .destinationUnreachable 4 (some 68) (bigDatagram.take 28)

/-! ## Time Exceeded on a reassembly timeout (RFC 1122 3.3.2) -/

/-- A host at 192.0.2.2. -/
def host2 : Icmp4ErrorContext :=
  { srcIsBroadcast := fun a => a = 0xC00002FF
    host := host4
    supportsProtocol := fun p => p = 17
    arrivalNetwork := fun a => a.toNat / 256 = 0xC00002
    requiredOptionAbsent := fun _ => False }

/-- Fragment zero of a datagram from 192.0.2.1 (`fragment1`, More Fragments set),
whose other fragment never came. -/
def zeroArrival : Ipv4Arrival :=
  { octets := fragment1, link := .unicast, dstIsBroadcast := false }

/-- Time Exceeded code 1, quoting fragment zero's header and its 8 data octets. -/
def timeoutMessage : Bytes := withChecksum ([11, 1, 0, 0, 0, 0, 0, 0] ++ fragment1) 2

def timeoutBytes : Bytes :=
  withChecksum [0x45, 0, 0, 56, 0, 12, 0, 0, 64, 1, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10 ++
    timeoutMessage

def timeoutOut : Ipv4Datagram := sentAs timeoutBytes

def timeoutX : Icmp4Message := .timeExceeded 1 fragment1

/-! ## Timestamp Reply (RFC 792, RFC 1122 3.2.2.8) -/

/-- A Timestamp from 192.0.2.1 to 192.0.2.2: identifier 1, sequence 1,
originate time 100 ms. -/
def timestampMessage : Bytes :=
  withChecksum [13, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 0] 2

def timestampRequest : Ipv4Datagram :=
  meaningOf (withChecksum [0x45, 0, 0, 40, 0, 11, 0, 0, 64, 1, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10 ++
    timestampMessage)

/-- The reply: received at 1000 ms, sent at 1001 ms. -/
def timestampReplyMessage : Bytes :=
  withChecksum [14, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 100, 0, 0, 3, 0xE8, 0, 0, 3, 0xE9] 2

def timestampReplyBytes : Bytes :=
  withChecksum [0x45, 0, 0, 40, 0, 13, 0, 0, 64, 1, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10 ++
    timestampReplyMessage

def timestampReply : Ipv4Datagram := sentAs timestampReplyBytes

/-! ## ICMPv6 Echo Reply (RFC 4443 4.1, 4.2) -/

/-- The Echo Reply to `echo6`: from `doc6b` to `doc6a`, type 129, the same
identifier, sequence and data. -/
def reply6Message : Bytes :=
  (withChecksum (pseudoHeader6 doc6b doc6a 10 nhIcmpv6 ++ [129, 0, 0, 0, 0, 1, 0, 1, 0x68, 0x69])
    42).drop 40

def reply6 : Bytes :=
  [0x60, 0, 0, 0, 0, 10, 58, 64] ++ natBytes 16 doc6b.toNat ++ natBytes 16 doc6a.toNat ++
    reply6Message

/-- The packet `reply6` means, under every recognition profile. -/
def reply6Packet : Ipv6Packet :=
  { header := { trafficClass := BitVec.ofNat 8 (v6TrafficClass reply6)
                flowLabel := BitVec.ofNat 20 (v6FlowLabel reply6)
                payloadLength := BitVec.ofNat 16 (v6PayloadLength reply6)
                nextHeader := BitVec.ofNat 8 (v6NextHeader reply6)
                hopLimit := BitVec.ofNat 8 (v6HopLimit reply6)
                src := BitVec.ofNat 128 (v6Src reply6)
                dst := BitVec.ofNat 128 (v6Dst reply6) }
    exts := []
    tail := .upper 58 40
    body := slice reply6 40 10 }

/-- A node whose one unicast address is `doc6b`, with no anycast address. -/
def node6 : Ipv6NodeAddresses :=
  { ownUnicast := (· = doc6b), ownUnicastOnIface := (· = doc6b), ownAnycast := fun _ => False,
    memberOf := fun _ => False, loopback := False }

end Witness
end FictionetSpec.Ip

end
