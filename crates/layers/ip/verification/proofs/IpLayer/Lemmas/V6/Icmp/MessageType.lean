import IpLayer.Lemmas.V6.Icmp.V6BuildEchoReplyWitness

/-! # What the type of an ICMPv6 message says of it, and what the rules do with an error -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerV6

/-- The type octet of a message read as `x`. -/
theorem type_of_meaning {m : Bytes} {x : Icmp6Message} (read : icmp6Meaning m = some x) :
    match x with
    | .echoRequest .. => icmpType m = 128 ∧ 8 ≤ m.length
    | .echoReply .. => icmpType m = 129
    | .otherInformational .. => 128 < icmpType m
    | _ => icmpType m < 128 := by
  unfold icmp6Meaning at read
  dsimp only at read
  split_ifs at read <;> cases read <;> grind [icmp6IsKnown]

/-- An error is no message of Neighbor Discovery, which fragments would forbid. -/
theorem not_discovery_of_lt {t : Nat} (low : t < 128) : icmp6NdNoFragmentType t = false := by
  unfold icmp6NdNoFragmentType
  simp
  omega

theorem lt_of_quote {m quote : Bytes} {x : Icmp6Message} (read : icmp6Meaning m = some x)
    (about : errorQuote6 x = some quote) : icmpType m < 128 := by
  have type := type_of_meaning read
  cases x <;> first | exact type | cases about

/-- The quote of an error follows its first 8 octets. -/
theorem quote_eq_drop {m quote : Bytes} {x : Icmp6Message} (read : icmp6Meaning m = some x)
    (about : errorQuote6 x = some quote) : quote = m.drop 8 := by
  unfold icmp6Meaning at read
  dsimp only at read
  split_ifs at read <;> cases read <;> cases about <;> simp [List.drop_drop]

/-- **RFC 4443 2.4 (a), (d).** An error goes to the transport of the packet it quotes, or is dropped without one. A
Packet Too Big of less than 1280 octets is none (RFC 8201 4). -/
theorem error_allowed {cfg : Ipv6Config} {n : Ipv6NodeAddresses} {source destination : BitVec 128}
    {m quote : Bytes} {x : Icmp6Message} {fragments : Bool} (read : icmp6Meaning m = some x)
    (about : errorQuote6 x = some quote) (size : ∀ mtu q, x = .packetTooBig mtu q → ipv6MinMtu ≤ mtu.toNat) :
    Icmp6AllowedAction cfg ipChoices.recognizes6 false n source destination m x
      (match deliveredQuotedProtocol6 quote with
        | some protocol => .toUpperLayer protocol x
        | none => .discard) false fragments := by
  have type := not_discovery_of_lt (lt_of_quote read about)
  cases x <;> cases about
  case packetTooBig mtu =>
    have large : ¬ mtu.toNat < ipv6MinMtu := Nat.not_lt.mpr (size _ _ rfl)
    cases delivered : deliveredQuotedProtocol6 quote <;>
      simp [Icmp6AllowedAction, Icmp6MessageAction, read, type, large, delivered]
  all_goals
    cases delivered : deliveredQuotedProtocol6 _ <;>
      simp [Icmp6AllowedAction, Icmp6MessageAction, read, type, delivered, ipChoices, RfcFormIpReading.ipHostChoices]

/-- A Destination Unreachable or Parameter Problem that names a transport goes nowhere else. -/
theorem goes_up_of_allowed {cfg : Ipv6Config} {recognizes : Nat → Bool} {refused fragments : Bool} {n : Ipv6NodeAddresses}
    {source destination : BitVec 128} {m quote : Bytes} {x : Icmp6Message} {act : Icmp6Action} {protocol : Nat} {code : BitVec 8}
    {pointer : BitVec 32} (is : x = .destinationUnreachable code quote ∨ x = .parameterProblem code pointer quote)
    (named : deliveredQuotedProtocol6 quote = some protocol)
    (allowed : Icmp6AllowedAction cfg recognizes refused n source destination m x act false fragments) :
    act = .toUpperLayer protocol x := by
  have read : icmp6Meaning m = some x := by rcases is with rfl | rfl <;> exact allowed.1
  have type : icmp6NdNoFragmentType (icmpType m) = false :=
    not_discovery_of_lt (lt_of_quote (quote := quote) read (by rcases is with rfl | rfl <;> rfl))
  rcases is with rfl | rfl <;> simpa [Icmp6AllowedAction, Icmp6MessageAction, read, type, named] using allowed

end IpLayerV6
