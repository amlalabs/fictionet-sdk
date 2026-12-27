import Ip.Spec.Transport

/-! # Named views of `rfc/ip`'s receive rules

`Recv6` on a transport datagram, by name: each view is a structure with one named field per
conjunct of the spec's definition, in the spec's order and with the spec's text, and the two
theorems between them. -/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host

/-- Where a received IPv6 datagram is delivered (the last part of `Recv6` on `.transport`), by
name. -/
structure Recv6Delivered (cfg : HostConfig) (p : List UInt8) (linkGroup : Bool) (d : Received)
    (position : Nat) (spec : Option (List UInt8)) (interfaces : List (List UInt8)) : Prop where
  spec_dest : SpecDest cfg true (destination6 p) spec
  interfaces_ok : InterfaceAddresses cfg true interfaces
  received_eq : d = received6 cfg p position linkGroup spec interfaces

/-- The facts of `Recv6 cfg p linkGroup (.transport protocol d)` at `position` (RFC 8200 4,
RFC 1122 3.2.1), by name. -/
structure Recv6TransportFields (cfg : HostConfig) (p : List UInt8) (linkGroup : Bool) (protocol : Nat)
    (d : Received) (position : Nat) : Prop where
  accepted : Accepted6 cfg p protocol position
  not_icmp : protocol ≠ 58
  not_esp : protocol ≠ 50
  not_ah : protocol ≠ 51
  upper : cfg.upper6 protocol = true
  delivered : ∃ spec interfaces, Recv6Delivered cfg p linkGroup d position spec interfaces

/-- `Recv6` on `.transport`, read by name. -/
theorem Recv6.transport_fields {cfg : HostConfig} {p : List UInt8} {linkGroup : Bool} {protocol : Nat}
    {d : Received} (h : Recv6 cfg p linkGroup (.transport protocol d)) :
    ∃ position, Recv6TransportFields cfg p linkGroup protocol d position := by
  obtain ⟨position, x_accepted, x_not_icmp, x_not_esp, x_not_ah, x_upper, spec, interfaces,
    x_spec_dest, x_interfaces_ok, x_received_eq⟩ := h
  exact ⟨position, { accepted := x_accepted, not_icmp := x_not_icmp, not_esp := x_not_esp,
                     not_ah := x_not_ah, upper := x_upper,
                     delivered := ⟨spec, interfaces, { spec_dest := x_spec_dest,
                                                       interfaces_ok := x_interfaces_ok,
                                                       received_eq := x_received_eq }⟩ }⟩

/-- `Recv6` on `.transport`, from its named facts. -/
theorem Recv6TransportFields.spec {cfg : HostConfig} {p : List UInt8} {linkGroup : Bool} {protocol : Nat}
    {d : Received} {position : Nat} (h : Recv6TransportFields cfg p linkGroup protocol d position) :
    Recv6 cfg p linkGroup (.transport protocol d) := by
  obtain ⟨spec, interfaces, hd⟩ := h.delivered
  exact ⟨position, h.accepted, h.not_icmp, h.not_esp, h.not_ah, h.upper, spec, interfaces,
    hd.spec_dest, hd.interfaces_ok, hd.received_eq⟩

end FictionetSpec.Ip.Host
