import FictionetLayerUdp
import UdpLayer.Effect.AddressList
import UdpLayer.Effect.AnyGroup4
import UdpLayer.Effect.AnyGroup6
import Library

/-! # `any_group`, the one place proofs read it

`any_group addresses` answers whether any of the host's IPv4 or IPv6
addresses is a group address. `Udp::new` refuses addresses that hold one.

`any_group_eq` states its answer from what the addresses read as
(`ReadsAs`); `any_group_ok` says a run of it read both lists. This is the
only file that unfolds `any_group`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- Whether any of the host's addresses is a group address. -/
def anyGroupOf (a : AddressLists) : Bool := a.v4.val.any isGroup4 || a.v6.val.any isGroup6

/-- `any_group` answers `anyGroupOf` of what the addresses read as. -/
theorem any_group_eq {AD : Type} {inst : memory.AddressList AD} {ad : AD} {a : AddressLists}
    (reads : ReadsAs inst ad a) : any_group inst ad = ok (anyGroupOf a) := by
  unfold any_group anyGroupOf
  rw [reads.ipv4, bind_ok, any_group4_eq, bind_ok, reads.ipv6, bind_ok, any_group6_eq, bind_ok]

/-- A run of `any_group` read both of the host's address lists. -/
theorem any_group_ok {AD : Type} {inst : memory.AddressList AD} {ad : AD} {b : Bool}
    (h : any_group inst ad = ok b) : ∃ v4 v6, inst.ipv4 ad = ok v4 ∧ inst.ipv6 ad = ok v6 := by
  unfold any_group at h
  obtain ⟨v4, h4, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨v6, h6, -⟩ := Library.bind_ok_inv h
  exact ⟨v4, v6, h4, h6⟩

end UdpEffect
