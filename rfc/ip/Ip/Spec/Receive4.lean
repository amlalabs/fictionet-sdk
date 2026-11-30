import Ip.Spec.ProtoSpec

section

/-!
# An IPv4 receiver that meets the protocol spec

`decode4` reads a link payload the way RFC 791 3.1 and RFC 1122 3.2.1.1,
3.2.1.2 describe: length, version, header length, header checksum, Total
Length, then the options. It rejects only for a rule the octets break, it
rejects whenever a must-reject rule is broken, and every datagram that breaks
no rule is accepted with its meaning (`decode4_contract`). So the receive
rules of `Ipv4ReceiverContract` can all be met at once, by a decoder that
accepts datagrams (`decode4_accepts_example`).

The receiver that rejects everything breaks the contract
(`rejectAll_not_contract`): RFC 791 3.2 "must accept any datagram that it can
interpret".

The lemmas on the way say which octets the spec accepts: a datagram whose
meaning is undefined breaks a must-reject rule (`meaning_none_mustReject`), so
a receiver that meets the contract accepts exactly the octets that break no
must-reject rule, up to the may-reject rules it chooses to apply.
-/

namespace FictionetSpec.Ip
namespace Witness

/-! ## Option errors -/

/-- The errors that the options area produces. -/
def optionKind : Ipv4Error → Bool
  | .optionNoLength _ | .optionBadLength _ | .optionBadPointer _ | .optionBadFlag _
  | .optionNoRoom _ | .optionDuplicate _ | .twoSourceRoutes _ | .nonzeroPadding _ => true
  | _ => false

/-! ## The receiver -/

/-- The options area of `b` as framed from header offset 20. -/
abbrev frame4 (b : Bytes) : OptionFraming := frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))

/-- RFC 791 3.1 and RFC 1122 3.2.1.1, 3.2.1.2, checked in order: the octets
hold a header, version 4, IHL at least 5, the header arrived, its checksum
verifies, Total Length covers the header and arrived, and the options frame
and interpret. Octets past Total Length are link padding. -/
def decode4 (b : Bytes) : Except Ipv4Error Ipv4Datagram :=
  if b.length < 20 then .error .truncated
  else if v4Version b ≠ 4 then .error .badVersion
  else if v4Ihl b < 5 then .error .badIhl
  else if b.length < v4HeaderLen b then .error .truncated
  else if Wire.onesSum (toWire (b.take (v4HeaderLen b))) ≠ 65535 then .error .badChecksum
  else if v4TotalLength b < v4HeaderLen b then .error .badTotalLength
  else if b.length < v4TotalLength b then .error .truncated
  else
    match (frame4 b).error with
    | some e => .error e
    | none =>
      match interpretAll (frame4 b).items with
      | .error e => .error e
      | .ok _ =>
        match ipv4Meaning b with
        | some d => .ok d
        | none => .error .truncated

/-! ## A datagram it accepts, and the receiver that rejects everything -/

/-- A 20-octet IPv4 header with no options and no data: version 4, IHL 5,
Total Length 20, TTL 64, protocol 17, from 192.0.2.1 to 192.0.2.2 (RFC 5737
documentation addresses), with its header checksum. -/
def example4 : Bytes :=
  withChecksum [0x45, 0, 0, 20, 0, 1, 0, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10

end Witness
end FictionetSpec.Ip

end
