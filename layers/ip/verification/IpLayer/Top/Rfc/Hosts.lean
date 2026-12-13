import IpLayer.Lemmas.Build
import IpLayer.Inv.Six
import IpLayer.Lemmas.Runs
import RfcFormIpReading
import IpLayer.Top.Rfc.IpRelCore

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-! # The hosts of a configuration (`HostsOf`)

`rfc/ip`'s host follows its IPv6 addresses and default router (`Whole.Hosts`).
The hosts IP refines are those of its configuration for every address list and
router (`HostsOf`); the configuration for the addresses and router the RFC
state holds is `hostOf` of the configuration with IP's current IPv6 gateway and
addresses (`hostsOf_now`). -/

/-- `H` is the hosts of the configuration `c₀` with the IPv4 addresses `e4` and the groups
`g4` and `g6`, for every IPv6 address list and default router. -/
def HostsOf (H : Whole.Hosts) (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) : Prop :=
  ∀ held router, H.hostAt held router =
    RfcFormIpReading.ipHostAt c₀.gateway4 c₀.hop_limit c₀.mtu c₀.reassembly_timeout_ms c₀.loopback
      (e4.map fun e => (e.address, e.«prefix»)) g4 g6 held router

/-- The configuration `ipHostAt` gives for the addresses `e6` and the router a native gateway
names is `ipHostOf`'s with that gateway. -/
theorem ipHostAt_eq (gw4 : U32) (gw6 : U128) (hl : U8) (mtu : Usize) (rm : U64) (lb : Bool)
    (e4 : List (U32 × U8)) (e6 : List (U128 × U8)) (g4 : List U32) (g6 : List U128) :
    RfcFormIpReading.ipHostAt gw4 hl mtu rm lb e4 g4 g6
        (e6.map fun e => (natBytes 16 e.1.val, e.2.val)) (routerOf gw6) =
      RfcFormIpReading.ipHostOf gw4 gw6 hl mtu rm lb e4 e6 g4 g6 := by
  unfold RfcFormIpReading.ipHostAt RfcFormIpReading.ipHostOf routerOf
  congr 1
  · funext a; simp [List.any_map, Function.comp_def]
  · funext a; simp [List.any_map, Function.comp_def]
  · funext a
    simp only [List.any_map, Function.comp_def]
    congr 1
    funext e
    rw [beNat_natBytes, Nat.mod_eq_of_lt (by have := e.1.hBounds; simpa using this)]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := e.1.hBounds; simpa using this)
  · split <;> rfl

/-- The default router of the RFC state's addresses is the native gateway. -/
theorem _root_.IpLayerSend.SixRel.defaultRouter {six : Configured6} {e6 : List Cidr6} {gw : U128} {v : Whole.Six}
    (h : SixRel six e6 gw v) : v.defaultRouter = routerOf gw := by
  unfold Whole.Six.defaultRouter
  rw [h.gateway, h.router, h.default]
  unfold routerOf
  by_cases hg : six.gateway = 0#u128 <;> simp [hg]

/-- The configuration of the RFC state's addresses, for hosts of `c₀`, is `hostOf` of the
configuration that differs from `c₀` only in its IPv6 gateway, with the addresses IP holds. -/
theorem hostsOf_now {H : Whole.Hosts} {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} {six : Configured6} {v : Whole.Six}
    (hH : HostsOf H c₀ e4 g4 g6) (hc : GatewayOf c₀ c)
    (h : SixRel six e6 c.gateway6 v) : H.now v = hostOf c e4 e6 g4 g6 := by
  unfold Whole.Hosts.now
  unfold GatewayOf at hc
  rw [hH, h.held, h.defaultRouter, hc]
  unfold hostOf
  rw [← ipHostAt_eq, List.map_map]
  rfl

/-- Every configuration of hosts of one configuration has its IPv4 reassembly timeout. -/
theorem hostsOf_timed {H : Whole.Hosts} {c₀ : Config} {e4 : List Cidr4} {g4 : List U32}
    {g6 : List U128} (hH : HostsOf H c₀ e4 g4 g6) : IpLayerRuns.Timed H := by
  intro v v'
  unfold Whole.Hosts.now
  rw [hH, hH]
  rfl

end IpLayerTop
