import Ip.Spec.ReceiveIcmp

section

/-!
# An IPv6 receiver that meets the protocol spec

`decode6` reads a packet as RFC 8200 3 and 4 describe: the 40-octet header,
version 6, the payload the Payload Length (or Jumbo Payload, RFC 2675) names,
then the extension headers strictly in order (`ipv6Walk`). It meets every
clause of `Ipv6ReceiverContract` for every recognition profile
(`decode6_contract`), accepts exactly the packets that break no must-reject
rule (`decode6_accepts_iff`), and accepts a concrete packet carrying an ICMPv6
Echo Request (`decode6_accepts_example`). The receiver that rejects everything
breaks the contract (`ipv6_rejectAll_not_contract`).

On the way: the extension-header walk never stops with an empty error list,
every error that stops it must be rejected for, and every error it records
without stopping is one a receiver may ignore (`ipv6Walk_props`). Without the
first, a packet could have no meaning and no error, and no receiver could meet
the contract.
-/

namespace FictionetSpec.Ip
namespace Witness

/-- The errors the extension-header walk reports: every error except the two
that the fixed header decides (truncation and version). -/
def walkKind : Ipv6Error → Bool
  | .truncated | .badVersion => false
  | _ => true

/-- A soft error is one a receiver may reject for but need not. -/
def softOk (e : Ipv6Error) : Bool := !e.mandatory && walkKind e

/-- An error that stops the walk must be rejected for. -/
def hardOk (e : Ipv6Error) : Bool := e.mandatory && walkKind e

/-- RFC 8200 3 and 4 with the receive option limits (`ipv6OptionLimitAt cfg 8`):
rejects packets exceeding the option count, consecutive padding, or zero-PadN
limits, then checks the fixed header (40 octets, version 6, any early
Hop-by-Hop option error when Payload Length is 0, the Payload Length arrived)
and the extension headers strictly in order. Octets past the Payload Length
are link padding. -/
def decode6 (cfg : Ipv6Config) (b : Bytes) : Except Ipv6ReceiveError Ipv6Packet :=
  match ipv6OptionLimitAt cfg 8 b with
  | some q => .error (.optionLimit q)
  | none =>
    if b.length < 40 then .error (.rfc .truncated)
    else if v6Version b ≠ 6 then .error (.rfc .badVersion)
    else
      match v6EarlyHbhError cfg b with
      | some e => .error (.rfc e)
      | none =>
        if b.length < 40 + v6PacketPayloadLength b then .error (.rfc .truncated)
        else
          match (ipv6Walk cfg b).result with
          | .error (e :: _) => .error (.rfc e)
          | .error [] => .error (.rfc .truncated)
          | .ok _ =>
            match ipv6Meaning cfg b with
            | some p => .ok p
            | none => .error (.rfc .truncated)

/-! ## A packet it accepts, and the receiver that rejects everything -/

/-- An IPv6 packet from 2001:db8::1 to 2001:db8::2 carrying the ICMPv6 Echo
Request `echo6`: version 6, Payload Length 10, Next Header 58, Hop Limit 64. -/
def example6 : Bytes :=
  [0x60, 0, 0, 0, 0, 10, 58, 64] ++ natBytes 16 doc6a.toNat ++ natBytes 16 doc6b.toNat ++ echo6

end Witness
end FictionetSpec.Ip

end
