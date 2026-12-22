import StackProofs.Top.Glue.PollEntryIpConfiguredSix
import IpLayer.Top.Rfc.Hosts

/-! The state of the RFC model of an IP host whose addresses, routes and settings change,
and the RFC host it reads as. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- Convert a native IPv4 static route entry into the RFC spec's `StaticRoute4`. -/
def toSpecRoute4 (r : routes.Route4) : StaticRoute4 :=
  ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩

/-- Convert a native IPv6 static route entry into the RFC spec's `StaticRoute6`. -/
def toSpecRoute6 (r : routes.Route6) : StaticRoute6 :=
  ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩

/-- Host family for an IP host whose base parameters come from `c₀` with starting
IPv4 default gateway `gw4`, IPv4 addresses `e4`, multicast groups `g4`/`g6`, and
starting IPv6 state `six₀`. The IPv4 default gateway, the loopback setting and the IPv4
reassembly timeout are the state's (`Whole.Hosts.now`); at the start the gateway is `gw4`
and the others are `c₀`'s. -/
def hostsOfConfig (c₀ : Config) (gw4 : U32) (e4 : List Cidr4)
    (g4 : List U32) (g6 : List U128) (six₀ : Whole.Six) : Whole.Hosts where
  hostAt held router gateway4 loopback timeout :=
    RfcFormIpReading.ipHostAt c₀.hop_limit c₀.mtu
      (e4.map fun e => (e.address, e.«prefix»)) g4 g6 held router gateway4 loopback timeout
  six₀ := six₀
  gateway4₀ := RfcFormIpReading.ipGateway4 gw4
  loopback₀ := c₀.loopback
  timeout4₀ := c₀.reassembly_timeout_ms.val

theorem hostsOfConfig_now {c₀ c : Config} {gw4 : U32} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six} {six : Configured6} {q : Whole.State}
    {room : Nat} (hc : c = { c₀ with gateway4 := gw4, gateway6 := c.gateway6 })
    (hSix : ConfiguredSix six e6 c.gateway6 room q.six)
    (hg : q.gateway4 = RfcFormIpReading.ipGateway4 gw4)
    (hl : q.loopback = c.loopback) (ht : q.timeout4 = c.reassembly_timeout_ms.val) :
    (hostsOfConfig c₀ gw4 e4 g4 g6 six₀).now q = hostOf c e4 e6 g4 g6 := by
  have hH : HostsOf (hostsOfConfig c₀ gw4 e4 g4 g6 six₀) { c₀ with gateway4 := gw4 } e4 g4 g6 :=
    fun _ _ _ _ _ => rfl
  unfold Whole.Hosts.now
  rw [hH, hSix.held, hSix.defaultRouter, hg, hl, ht, hc]
  unfold hostOf
  rw [← ipHostAt_eq, List.map_map]
  rfl

theorem hostsOf_eq_hostsOfConfig {H : Whole.Hosts} {c₀ : Config} {e4 : List Cidr4}
    {g4 : List U32} {g6 : List U128} (hH : HostsOf H c₀ e4 g4 g6) (q : Whole.State) :
    H.now q = (hostsOfConfig c₀ c₀.gateway4 e4 g4 g6 H.six₀).now q := by
  unfold Whole.Hosts.now hostsOfConfig
  exact hH q.six.held q.six.defaultRouter q.gateway4 q.loopback q.timeout4

/-- Live evolving RFC state for a post-commit IP host: current IPv4 default router,
IPv4 addresses, installed IPv4 and IPv6 static route tables, whether it answers for any
address, the multicast groups it has joined, the IPv4 reassembly timeout set now, and the
`Whole.State`. Each open reassembly keeps the deadline it was opened with
(`Reassembly.deadline`), and each IPv4 identification row its own hold, so no older
timeout is kept here. -/
structure IpEvolvedState where
  anyIp : Bool
  groups4 : List U32
  groups6 : List U128
  timeout4 : U64
  gateway4 : U32
  addrs4 : List Cidr4
  routes4 : List routes.Route4
  routes6 : List routes.Route6
  q : Whole.State

/-- The settings `c₀` the host was built with, with `any_ip` and the IPv4 reassembly
timeout as they are now. -/
abbrev IpEvolvedState.settings (c₀ : Config) (st : IpEvolvedState) : Config :=
  { c₀ with any_ip := st.anyIp, reassembly_timeout_ms := st.timeout4 }

def IpEvolvedState.hosts (c₀ : Config) (st : IpEvolvedState) : Whole.Hosts :=
  hostsOfConfig (st.settings c₀) st.gateway4 st.addrs4 st.groups4 st.groups6 st.q.six

def IpEvolvedState.hostConfig (c₀ : Config) (st : IpEvolvedState) : HostConfig :=
  (st.hosts c₀).now st.q

#print axioms hostsOfConfig_now
#print axioms hostsOf_eq_hostsOfConfig

end StackGlue.Poll
