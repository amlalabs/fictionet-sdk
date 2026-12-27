import UdpLayer.Lemmas.Rfc.Sources

/-! # Pairs of addresses, as `udp_addresses` and as `rfc/udp` pair them -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

variable {a b a' b' : fictionet_core.addresses.Address}

theorem same_ip_of_pair {pair : fictionet_proto_udp.datagram.Addresses}
    (one_family : udp_addresses a b = ok (some pair)) : ∃ A, SameIp a b A := by
  cases a with
  | V4 a =>
    cases b with
    | V4 b => exact ⟨.v4 (octs a.val) (octs b.val) (by simp) (by simp), rfl, rfl⟩
    | V6 b => simp [UdpEffect.udp_addresses_v4_v6] at one_family
  | V6 a =>
    cases b with
    | V4 b => simp [UdpEffect.udp_addresses_v6_v4] at one_family
    | V6 b => exact ⟨.v6 (octs a.val) (octs b.val) (by simp) (by simp), rfl, rfl⟩

theorem pair_swap {pair : fictionet_proto_udp.datagram.Addresses}
    (one_family : udp_addresses a b = ok (some pair)) :
    ∃ swapped, udp_addresses b a = ok (some swapped) := by
  cases a <;> cases b <;>
    simp_all [UdpEffect.udp_addresses_v4, UdpEffect.udp_addresses_v6,
      UdpEffect.udp_addresses_v4_v6, UdpEffect.udp_addresses_v6_v4]

theorem same_ip_octets {A : Udp.IpAddrs} (named : SameIp a b A) :
    A.src = (toAddress a).octets ∧ A.dst = (toAddress b).octets := by
  match a, b, A, named with
  | .V4 _, .V4 _, .v4 _ _ _ _, ⟨hs, hd⟩ => exact ⟨hs.symm, hd.symm⟩
  | .V6 _, .V6 _, .v6 _ _ _ _, ⟨hs, hd⟩ => exact ⟨hs.symm, hd.symm⟩

theorem same_ip_unique {A B : Udp.IpAddrs} (named : SameIp a b A) (also : SameIp a b B) :
    A = B := by
  match a, b, A, B, named, also with
  | .V4 _, .V4 _, .v4 _ _ _ _, .v4 _ _ _ _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ => rfl
  | .V6 _, .V6 _, .v6 _ _ _ _, .v6 _ _ _ _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ => rfl

/-- A datagram to a single host has its destination as its specific one. -/
theorem specific_valid {A : Udp.IpAddrs} {sourceInvalid : Bool} (named : SameIp a b A)
    (single : (toAddress b).groupAddress = false) :
    Udp.SpecificDestinationValid { addrs := A, sourceInvalid } := by
  match a, b, A, named with
  | .V6 _, .V6 _, .v6 _ _ _ _, _ => rfl
  | .V4 _, .V4 b, .v4 _ _ _ _, ⟨_, rfl⟩ =>
    obtain ⟨o, list⟩ := v4_list b
    simp [Udp.SpecificDestinationValid, toAddress, Udp.Host.Address.groupAddress,
      Udp.Host.Address.multicast, Udp.Host.Address.limitedBroadcast, list, ueq] at single ⊢
    exact ⟨single.2, by omega, rfl⟩

theorem to_address_inj (same_octets : (toAddress a).octets = (toAddress b).octets) : a = b :=
  addrOcts_inj (by cases a <;> cases b <;> exact same_octets)

end UdpLayerRfc
