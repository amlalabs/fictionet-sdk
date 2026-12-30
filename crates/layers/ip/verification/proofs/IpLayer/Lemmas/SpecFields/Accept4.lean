import Ip.Spec.Transport

/-! # Named views of `rfc/ip` IPv4 acceptance

Views of `Accepted4`, of `validSource4` holding, and of the acquisition case of
`Recv4WithAcquiring`. Each view is a structure with one named field per
conjunct of the spec's definition, in the spec's order and with the spec's
text, and the theorems between them; proofs read the facts by name. -/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host

open FictionetSpec.Ip (byteAt slice v4Ihl v4Tos v4Protocol v4MF v4FragmentOffset RawOption frameIpv4Options)

/-- The facts of `Accepted4` (RFC 791 3.2, RFC 1122 3.2.1), by name. -/
structure Accepted4Fields (cfg : HostConfig) (p : List UInt8) (link : LinkCast)
    (timestamps : Bool) : Prop where
  well_formed : WellFormed4 p
  whole : Whole4 p
  addressed : Addressed4 cfg p link
  clean : Clean4 p timestamps

/-- `Accepted4`, read by name. -/
theorem Accepted4.fields {cfg : HostConfig} {p : List UInt8} {link : LinkCast} {timestamps : Bool}
    (hview : Accepted4 cfg p link timestamps) : Accepted4Fields cfg p link timestamps := by
  obtain ⟨x_well_formed, x_whole, x_addressed, x_clean⟩ := hview
  exact ⟨x_well_formed, x_whole, x_addressed, x_clean⟩

/-- `Accepted4`, from its named facts. -/
theorem Accepted4Fields.spec {cfg : HostConfig} {p : List UInt8} {link : LinkCast}
    {timestamps : Bool} (hview : Accepted4Fields cfg p link timestamps) :
    Accepted4 cfg p link timestamps := by
  obtain ⟨x_well_formed, x_whole, x_addressed, x_clean⟩ := hview
  exact ⟨x_well_formed, x_whole, x_addressed, x_clean⟩

/-- An admitted IPv4 source meets the ordinary source rules. -/
theorem Addressed4.valid_source {cfg : HostConfig} {p : List UInt8} {link : LinkCast}
    (addressed : Addressed4 cfg p link) : validSource4 cfg (source4 p) = true :=
  (Bool.and_eq_true_iff.mp addressed.2.1).1

/-- The facts of `validSource4 cfg a = true` (RFC 1122 3.2.1.3), by name. -/
structure ValidSource4Fields (cfg : HostConfig) (a : List UInt8) : Prop where
  not_limited : limited4 a = false
  not_link_local_broadcast : linkLocalBroadcast4 a = false
  not_broadcast : cfg.broadcast4 a = false
  not_multicast : multicast4 a = false
  not_loopback : loopback4 a = false

/-- `validSource4`, read by name. -/
theorem validSource4_fields {cfg : HostConfig} {a : List UInt8}
    (hview : validSource4 cfg a = true) : ValidSource4Fields cfg a := by
  unfold validSource4 at hview
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hview
  obtain ⟨⟨⟨⟨x_not_limited, x_not_link_local_broadcast⟩, x_not_broadcast⟩, x_not_multicast⟩, x_not_loopback⟩ := hview
  exact ⟨x_not_limited, x_not_link_local_broadcast, x_not_broadcast, x_not_multicast, x_not_loopback⟩

/-- The facts of the acquisition case of `Recv4WithAcquiring` handing a datagram
up (RFC 1122 3.3.6, RFC 2131 4.1), with its witness, by name. -/
structure Recv4AcquisitionFields (cfg : HostConfig) (acquiring : Bool) (p : List UInt8)
    (link : LinkCast) (protocol : Nat) (d : Received) (timestamps : Bool) : Type where
  acquisition : (AcceptedAcquiring4 cfg acquiring p link timestamps ∧ cfg.upper4 17 = true)
  protocol_udp : protocol = 17
  interfaces : List (List UInt8)
  interface_addresses : InterfaceAddresses cfg false interfaces
  received : d = { received4 cfg p link none interfaces with replyAllowed := false }

/-- `Recv4WithAcquiring` of a transport delivery, from the named facts of its acquisition case. -/
theorem Recv4AcquisitionFields.spec {cfg : HostConfig} {acquiring : Bool} {p : List UInt8}
    {link : LinkCast} {protocol : Nat} {d : Received} {timestamps : Bool}
    (hview : Recv4AcquisitionFields cfg acquiring p link protocol d timestamps) :
    Recv4WithAcquiring cfg acquiring p link (.transport protocol d) timestamps := by
  obtain ⟨x_acquisition, x_protocol_udp, x_interfaces, x_interface_addresses, x_received⟩ := hview
  exact Or.inr ⟨x_acquisition, x_protocol_udp, x_interfaces, x_interface_addresses, x_received⟩

end FictionetSpec.Ip.Host
