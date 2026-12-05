import Ip.Spec.Transport

/-! # Named views of `rfc/ip` transport delivery

Views of `Recv4` handing a datagram up, `RecvIcmp4` handing an error up, and
`AcceptedAcquiring4`. Each view is a structure with one named field per
conjunct of the spec's definition (of the matched case), in the spec's order
and with the spec's text, and the two theorems between them; proofs read the
facts by name. -/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host

open FictionetSpec.Ip (byteAt slice v4Ihl v4Tos v4Protocol v4MF v4FragmentOffset RawOption frameIpv4Options)

/-- The facts of `Recv4` handing a datagram up to a transport (RFC 791 3.3,
RFC 1122 3.4), with its witnesses, by name. -/
structure Recv4TransportFields (cfg : HostConfig) (p : List UInt8) (link : LinkCast)
    (protocol : Nat) (d : Received) (timestamps : Bool) : Type where
  accepted : Accepted4 cfg p link timestamps
  protocol_eq : protocol = v4Protocol p
  protocol_ne_icmp : protocol ≠ 1
  upper : cfg.upper4 protocol = true
  dest_spec : Option (List UInt8)
  interfaces : List (List UInt8)
  spec_dest : SpecDest cfg false (destination4 p) dest_spec
  interface_addresses : InterfaceAddresses cfg false interfaces
  received : d = received4 cfg p link dest_spec interfaces

/-- `Recv4` of a transport delivery, read by name. -/
theorem Recv4.transport_fields {cfg : HostConfig} {p : List UInt8} {link : LinkCast}
    {protocol : Nat} {d : Received} {timestamps : Bool}
    (hview : Recv4 cfg p link (.transport protocol d) timestamps) :
    Nonempty (Recv4TransportFields cfg p link protocol d timestamps) := by
  obtain ⟨x_accepted, x_protocol_eq, x_protocol_ne_icmp, x_upper, x_dest_spec, x_interfaces,
      x_spec_dest, x_interface_addresses, x_received⟩ := hview
  exact ⟨{
    accepted := x_accepted
    protocol_eq := x_protocol_eq
    protocol_ne_icmp := x_protocol_ne_icmp
    upper := x_upper
    dest_spec := x_dest_spec
    interfaces := x_interfaces
    spec_dest := x_spec_dest
    interface_addresses := x_interface_addresses
    received := x_received }⟩

/-- `Recv4` of a transport delivery, from its named facts. -/
theorem Recv4TransportFields.spec {cfg : HostConfig} {p : List UInt8} {link : LinkCast}
    {protocol : Nat} {d : Received} {timestamps : Bool}
    (hview : Recv4TransportFields cfg p link protocol d timestamps) :
    Recv4 cfg p link (.transport protocol d) timestamps := by
  obtain ⟨x_accepted, x_protocol_eq, x_protocol_ne_icmp, x_upper, x_dest_spec, x_interfaces,
      x_spec_dest, x_interface_addresses, x_received⟩ := hview
  exact ⟨x_accepted, x_protocol_eq, x_protocol_ne_icmp, x_upper, x_dest_spec, x_interfaces,
      x_spec_dest, x_interface_addresses, x_received⟩

/-- The facts of `RecvIcmp4` handing an ICMP error up to a transport (RFC 1122
3.2.2, 4.1.3.3, 4.2.3.9), with its witnesses, by name. -/
structure RecvIcmp4ErrorFields (cfg : HostConfig) (p : List UInt8) (link : LinkCast)
    (protocol : Nat) (e : Error) (timestamps : Bool) : Type where
  accepted : IcmpAccepted4 cfg p link timestamps
  upper : cfg.upper4 protocol = true
  quote : List UInt8
  error_quote : errorQuote4 (icmp4Message (payload4 p)) = some quote
  quoted_protocol : FictionetSpec.Ip.deliveredQuotedProtocol4 quote = some protocol
  dest_spec : Option (List UInt8)
  spec_dest : SpecDest cfg false (destination4 p) dest_spec
  error_eq : e = error4 p dest_spec quote

/-- `RecvIcmp4` of an error delivery, read by name. -/
theorem RecvIcmp4.error_fields {cfg : HostConfig} {p : List UInt8} {link : LinkCast}
    {protocol : Nat} {e : Error} {timestamps : Bool}
    (hview : RecvIcmp4 cfg p link (.error protocol e) timestamps) :
    Nonempty (RecvIcmp4ErrorFields cfg p link protocol e timestamps) := by
  obtain ⟨x_accepted, x_upper, x_quote, x_error_quote, x_quoted_protocol, x_dest_spec,
      x_spec_dest, x_error_eq⟩ := hview
  exact ⟨{
    accepted := x_accepted
    upper := x_upper
    quote := x_quote
    error_quote := x_error_quote
    quoted_protocol := x_quoted_protocol
    dest_spec := x_dest_spec
    spec_dest := x_spec_dest
    error_eq := x_error_eq }⟩

/-- `RecvIcmp4` of an error delivery, from its named facts. -/
theorem RecvIcmp4ErrorFields.spec {cfg : HostConfig} {p : List UInt8} {link : LinkCast}
    {protocol : Nat} {e : Error} {timestamps : Bool}
    (hview : RecvIcmp4ErrorFields cfg p link protocol e timestamps) :
    RecvIcmp4 cfg p link (.error protocol e) timestamps := by
  obtain ⟨x_accepted, x_upper, x_quote, x_error_quote, x_quoted_protocol, x_dest_spec,
      x_spec_dest, x_error_eq⟩ := hview
  exact ⟨x_accepted, x_upper, x_quote, x_error_quote, x_quoted_protocol, x_dest_spec,
      x_spec_dest, x_error_eq⟩

/-- The facts of `AcceptedAcquiring4` (RFC 1122 3.3.6, RFC 2131 4.1), with its
witness, by name. -/
structure AcceptedAcquiring4Fields (cfg : HostConfig) (acquiring : Bool) (p : List UInt8)
    (link : LinkCast) (timestamps : Bool) : Type where
  well_formed : WellFormed4 p
  clean : Clean4 p timestamps
  d : FictionetSpec.Ip.Ipv4Datagram
  meaning : ipv4Meaning p false timestamps = some d
  takes :
    let addresses : Ipv4HostConfig := {
      ownAddress := fun a => cfg.local4 (natBytes 4 a.toNat) = true
      directedBroadcast := fun a => cfg.broadcast4 (natBytes 4 a.toNat) = true
      memberOf := fun a => cfg.groups4 (natBytes 4 a.toNat) = true }
    Ipv4AcquiringTakes addresses acquiring (decide (link = .unicast)) d

/-- `AcceptedAcquiring4`, read by name. -/
theorem AcceptedAcquiring4.fields {cfg : HostConfig} {acquiring : Bool} {p : List UInt8}
    {link : LinkCast} {timestamps : Bool}
    (hview : AcceptedAcquiring4 cfg acquiring p link timestamps) :
    Nonempty (AcceptedAcquiring4Fields cfg acquiring p link timestamps) := by
  obtain ⟨x_well_formed, x_clean, x_d, x_meaning, x_takes⟩ := hview
  exact ⟨{
    well_formed := x_well_formed
    clean := x_clean
    d := x_d
    meaning := x_meaning
    takes := x_takes }⟩

/-- `AcceptedAcquiring4`, from its named facts. -/
theorem AcceptedAcquiring4Fields.spec {cfg : HostConfig} {acquiring : Bool} {p : List UInt8}
    {link : LinkCast} {timestamps : Bool}
    (hview : AcceptedAcquiring4Fields cfg acquiring p link timestamps) :
    AcceptedAcquiring4 cfg acquiring p link timestamps := by
  obtain ⟨x_well_formed, x_clean, x_d, x_meaning, x_takes⟩ := hview
  exact ⟨x_well_formed, x_clean, x_d, x_meaning, x_takes⟩

end FictionetSpec.Ip.Host
