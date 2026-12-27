import IpLayer.Lemmas.Host.AddrsValid
import IpLayer.Lemmas.V6.Base.ForUs6Loop

/-! # `Addr6Ok` is `rfc/ip`'s rule for an IPv6 address of the host (`Assignable`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerHost

/-- `Ip::addrs_valid` takes an IPv6 address (`Addr6Ok`) exactly when its prefix has at most 128 bits
and a host whose own address it is may use it: `Assignable`, one of the node's own unicast addresses
(RFC 4291 2.5.2, 2.5.3, 2.7). -/
theorem addr6Ok_iff_assignable {cfg : HostConfig} {cidr : Cidr6}
    (own : cfg.own6 (natBytes 16 cidr.address.val) = true) :
    Addr6Ok cidr ↔ cidr.«prefix».val ≤ 128 ∧ Assignable cfg true (natBytes 16 cidr.address.val) := by
  have small : cidr.address.val < 2 ^ 128 := cidr.address.hBounds
  simp only [Addr6Ok, Assignable, ↓reduceIte, own, length_natBytes, true_and,
    IpLayerV6.multicast6_natBytes _ small, IpLayerV6.loopback6_natBytes _ small,
    IpLayerV6.unspecified6_natBytes _ small, decide_eq_false_iff_not]
  tauto

/-- The host that holds the IPv6 addresses `held` may use each of them that `Ip::addrs_valid` takes. -/
theorem assignable_of_held {config : Config} {held4 : List Cidr4} {held : Addresses6} {groups4 : List U32}
    {groups6 : List U128} {cidr : Cidr6} (inside : cidr ∈ held.held) (takes : Addr6Ok cidr) :
    cidr.«prefix».val ≤ 128 ∧
      Assignable (hostOf config held4 held groups4 groups6) true (natBytes 16 cidr.address.val) :=
  (addr6Ok_iff_assignable (by
    rw [hostOf_own6, List.any_eq_true]
    exact ⟨cidr, inside, beq_self_eq_true _⟩)).mp takes

/-- An address `Assignable` to a host, with a prefix of at most 128 bits, is one IP takes. -/
theorem addr6Ok_of_assignable {cfg : HostConfig} {cidr : Cidr6} (short : cidr.«prefix».val ≤ 128)
    (may : Assignable cfg true (natBytes 16 cidr.address.val)) : Addr6Ok cidr := by
  have own : cfg.own6 (natBytes 16 cidr.address.val) = true := by
    simp only [Assignable, ↓reduceIte] at may
    exact may.2.1
  exact (addr6Ok_iff_assignable own).mpr ⟨short, may⟩

end IpLayerHost
