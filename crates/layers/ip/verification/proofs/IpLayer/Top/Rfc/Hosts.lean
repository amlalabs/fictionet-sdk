import IpLayer.Lemmas.Build
import IpLayer.Inv.Six
import IpLayer.Lemmas.Runs
import RfcFormIpReading
import IpLayer.Top.Rfc.IpRelCore
import IpLayer.Lemmas.Host.OnLink6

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
`g4` and `g6`, for every IPv6 address list, default router and IPv4 default gateway. -/
def HostsOf (H : Whole.Hosts) (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) : Prop :=
  ∀ held router gateway4 loopback timeout, H.hostAt held router gateway4 loopback timeout =
    RfcFormIpReading.ipHostAt c₀.hop_limit c₀.mtu
      (e4.map fun e => (e.address, e.«prefix»)) g4 g6 held router gateway4 loopback timeout

/-- The configuration `ipHostAt` gives for the addresses `e6` and the router a native gateway
names is `ipHostOf`'s with that gateway. -/
theorem ipHostAt_eq (gw4 : U32) (gw6 : U128) (hl : U8) (mtu : Usize) (rm : U64) (lb : Bool)
    (e4 : List (U32 × U8)) (e6 : List (U128 × U8)) (g4 : List U32) (g6 : List U128) :
    RfcFormIpReading.ipHostAt hl mtu e4 g4 g6
        (e6.map fun e => (natBytes 16 e.1.val, e.2.val)) (routerOf gw6)
        (RfcFormIpReading.ipGateway4 gw4) lb rm.val =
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
  · unfold RfcFormIpReading.ipGateway4; split <;> rfl
  · split <;> rfl

/-- The default router is the configured one, else the one the link named, in IP's table as in the rules. -/
theorem defaultRouter_of {six : Configured6} {gw : U128} {v : Whole.Six} (gateway : v.gateway = routerOf six.gateway)
    (router : v.router = routerOf six.router) (default : gw = if six.gateway = 0#u128 then six.router else six.gateway) :
    v.defaultRouter = routerOf gw := by
  unfold Whole.Six.defaultRouter
  rw [gateway, router, default]
  unfold routerOf
  by_cases none_ : six.gateway = 0#u128 <;> simp [none_]

/-- The default router of the RFC state's addresses is the native gateway. -/
theorem _root_.IpLayerSend.SixRel.defaultRouter {six : Configured6} {e6 : Addresses6} {gw : U128} {v : Whole.Six}
    (h : SixRel six e6 gw v) : v.defaultRouter = routerOf gw := defaultRouter_of h.gateway h.router h.default

/-- The addresses the RFC state configures are those of the native table. -/
theorem configuredOf_cidrs (six : Configured6) :
    (configuredOf six).map (·.cidr) = (six.addresses.val.take six.len.val).map cidr6Of := by
  have places : (six.addresses.val.take six.len.val).length ≤
      ((six.assigned.val.take six.len.val).zip
        ((six.deprecated.val.take six.len.val).zip (six.duplicate.val.take six.len.val))).length := by
    simp [six.addresses.property, six.assigned.property, six.deprecated.property, six.duplicate.property]
  unfold configuredOf placesOf
  rw [List.map_map, show ((·.cidr) ∘ fun e : Cidr6 × Bool × Bool × Bool => (⟨cidr6Of e.1, e.2.1, e.2.2.1, e.2.2.2⟩ : Whole.SixEntry)) =
    cidr6Of ∘ Prod.fst from rfl, ← List.map_map, List.map_fst_zip places]

/-- The configuration of the RFC state's addresses, for hosts of `c₀`, is `hostOf` of the
configuration that differs from `c₀` only in its IPv6 gateway, with the addresses IP holds. -/
theorem hostsOf_now_of {H : Whole.Hosts} {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} {six : Configured6} {q : Whole.State}
    (hH : HostsOf H c₀ e4 g4 g6) (hc : GatewayOf c₀ c)
    (held : q.six.held = e6.held.map cidr6Of) (networks : e6.configured = configuredCidrs six)
    (configured : q.six.configured = configuredOf six)
    (router : q.six.defaultRouter = routerOf c.gateway6)
    (hg : q.gateway4 = RfcFormIpReading.ipGateway4 c.gateway4) (hl : q.loopback = c.loopback)
    (ht : q.timeout4 = c.reassembly_timeout_ms.val) : H.now q = hostOf c e4 e6 g4 g6 := by
  unfold Whole.Hosts.now
  unfold GatewayOf at hc
  rw [hH, held, router, hg, hl, ht, hc]
  have near (a : List UInt8) : (q.six.configured.any fun e => Whole.onPrefix6 a e.cidr) =
      e6.configured.any fun e => (BitVec.ofNat 128 (beNat a 0 16) &&& mask6Of e.«prefix».val) ==
        (e.address.bv &&& mask6Of e.«prefix».val) := by
    have listed : (q.six.configured.any fun e => Whole.onPrefix6 a e.cidr) =
        (q.six.configured.map (·.cidr)).any (Whole.onPrefix6 a) := by rw [List.any_map]; rfl
    rw [listed, configured, configuredOf_cidrs, List.any_map, networks]
    exact congrArg (List.any _) (funext fun e => onPrefix6_eq a e)
  have there (a : List UInt8) := congrArg (·.onLink6 a)
    (ipHostAt_eq c.gateway4 c.gateway6 c.hop_limit c.mtu c.reassembly_timeout_ms c.loopback
      (e4.map fun e => (e.address, e.«prefix»)) (e6.held.map fun e => (e.address, e.«prefix»)) g4 g6)
  have swap (a b : HostConfig) (f g : List UInt8 → Bool) (hosts : a = b) (links : f = g) :
      ({ a with onLink6 := f } : HostConfig) = { b with onLink6 := g } := by subst hosts links; rfl
  unfold hostOf
  rw [← ipHostAt_eq, List.map_map]
  refine swap _ _ _ _ rfl (funext fun a => ?_)
  rw [Addresses6.networks, List.any_append, ← near a]
  refine congrArg (· || _) (Eq.trans ?_ ((there a).trans ?_))
  · rw [List.map_map]; rfl
  · exact List.any_map ..

/-- `hostsOf_now_of` for a table related by `SixRel`. -/
theorem hostsOf_now {H : Whole.Hosts} {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} {six : Configured6} {q : Whole.State}
    (hH : HostsOf H c₀ e4 g4 g6) (hc : GatewayOf c₀ c)
    (h : SixRel six e6 c.gateway6 q.six) (hg : q.gateway4 = RfcFormIpReading.ipGateway4 c.gateway4)
    (hl : q.loopback = c.loopback)
    (ht : q.timeout4 = c.reassembly_timeout_ms.val) : H.now q = hostOf c e4 e6 g4 g6 :=
  hostsOf_now_of hH hc h.held h.networks h.configured h.defaultRouter hg hl ht

end IpLayerTop
