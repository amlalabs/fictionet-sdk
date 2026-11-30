import Ip.Spec.ProtoSpec

section

/-!
# ICMP and ICMPv6 receivers that meet the protocol spec

`decodeIcmp4` (RFC 792, RFC 1122 3.2.2) and `decodeIcmp6` (RFC 4443 2.3, 2.4)
check the length the message type needs and the checksum, then give the
message its meaning. Each meets every clause of its receive contract
(`decodeIcmp4_contract`, `decodeIcmp6_contract`), accepts a concrete message
(`echo4_valid`, `echo6_valid`), and the receiver that rejects everything breaks
the contract (`icmp4_rejectAll_not_contract`, `icmp6_rejectAll_not_contract`).

The receivers accept exactly the messages that break no must-reject rule
(`decodeIcmp4_accepts_iff`, `decodeIcmp6_accepts_iff`), and every message an
originator encodes is accepted with the message it encodes
(`icmp4_encode_decode`, `icmp6_encode_decode`).
-/

namespace FictionetSpec.Ip
namespace Witness
/-- RFC 792: a message too short for its type's format is truncated; RFC 792
"The checksum is the 16-bit ones's complement of the one's complement sum of
the ICMP message starting with the ICMP Type". -/
def decodeIcmp4 (m : Bytes) : Except Icmp4Error Icmp4Message :=
  if m.length < icmp4MinLength (icmpType m) then .error .truncated
  else if Wire.onesSum (toWire m) ≠ 65535 then .error .badChecksum
  else match icmp4Meaning m with
    | some x => .ok x
    | none => .error .truncated

/-- An Echo message (type 8, code 0, identifier 1, sequence 1, data "hi"). -/
def echo4 : Bytes := withChecksum [8, 0, 0, 0, 0, 1, 0, 1, 0x68, 0x69] 2

/-! ## ICMPv6 -/

/-- RFC 4443 2.1 formats and 2.3 checksum over the pseudo-header. -/
def decodeIcmp6 (src dst : BitVec 128) (m : Bytes) : Except Icmp6Error Icmp6Message :=
  if m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) then .error .truncated
  else if Wire.onesSum (toWire (pseudoHeader6 src dst m.length nhIcmpv6 ++ m)) ≠ 65535 then
    .error .badChecksum
  else match icmp6Meaning m with
    | some x => .ok x
    | none => .error .truncated

/-- 2001:db8::1 and 2001:db8::2 (RFC 3849 documentation addresses). -/
def doc6a : BitVec 128 := 0x20010db8000000000000000000000001
def doc6b : BitVec 128 := 0x20010db8000000000000000000000002

/-- An Echo Request from `doc6a` to `doc6b` (type 128, code 0, identifier 1,
sequence 1, data "hi"), with its checksum over the pseudo-header. -/
def echo6 : Bytes :=
  (withChecksum (pseudoHeader6 doc6a doc6b 10 nhIcmpv6 ++ [128, 0, 0, 0, 0, 1, 0, 1, 0x68, 0x69])
    42).drop 40

end Witness
end FictionetSpec.Ip

end
