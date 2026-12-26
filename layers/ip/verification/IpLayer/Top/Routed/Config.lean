import IpLayer.Lemmas.Host.IsDirect4Loop

/-! # The settings of a host with static routes

`RoutedConfigOk` is `ConfigOk` with any MTU from 68 octets on, and `ConfigOk` gives it. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- The settings of a host are valid: `ConfigOk`, with an MTU of 68 octets (RFC 791 3.2) enough without
an IPv6 address. -/
structure RoutedConfigOk (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) : Prop where
  mtu_ge : (if e6.held = [] then 68 else 1280) ≤ c.mtu.val
  mtu_le : c.mtu.val ≤ 65535
  hop_limit_pos : 0 < c.hop_limit.val
  reassembly_timeout_pos : 0 < c.reassembly_timeout_ms.val
  addrs4_ok : ∀ e ∈ e4, Addr4Ok e4 e
  addrs6_ok : ∀ e ∈ e6.held, e.«prefix».val ≤ 128 ∧
    e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1
  groups4_ok : ∀ g ∈ g4, g.val / 2 ^ 28 = 14 ∧ g ≠ 0xe0000001#u32
  groups6_ok : ∀ g ∈ g6, g.val / 2 ^ 120 = 255 ∧ 2 ≤ (g.val / 2 ^ 112) % 16 ∧
    g ≠ mld.ALL_NODES ∧ 1280 ≤ c.mtu.val

theorem _root_.IpLayerHost.ConfigOk.routed {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32}
    {g6 : List U128} (ok : ConfigOk c e4 e6 g4 g6) : RoutedConfigOk c e4 e6 g4 g6 :=
  { ok with mtu_ge := by have := ok.mtu_ge; split_ifs at this ⊢ <;> omega }

/-- The same settings on a link of 1280 octets, with `any_ip` on or off. -/
theorem RoutedConfigOk.at1280 {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    (ok : RoutedConfigOk c e4 e6 g4 g6) {any : Bool} :
    ConfigOk { c with mtu := 1280#usize, any_ip := any } e4 e6 g4 g6 :=
  { ok with
    mtu_ge := by show (if e6.held = [] then 576 else 1280) ≤ (1280#usize : Usize).val; split <;> decide
    mtu_le := by show (1280#usize : Usize).val ≤ 65535; decide
    groups6_ok := fun g inside =>
      have valid := ok.groups6_ok g inside
      ⟨valid.1, valid.2.1, valid.2.2.1, by show 1280 ≤ (1280#usize : Usize).val; decide⟩ }

/-- The MTU of a host with an IPv6 address is an IPv6 one (RFC 8200 5). -/
theorem RoutedConfigOk.mtu6 {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    (ok : RoutedConfigOk c e4 e6 g4 g6) (some6 : e6.held ≠ []) : 1280 ≤ c.mtu.val := by
  simpa [some6] using ok.mtu_ge

end IpLayerTop
