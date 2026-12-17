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

/-- Host family for an IP host whose base parameters come from `c₀` with current
IPv4 default router `gw4`, IPv4 addresses `e4`, multicast groups `g4`/`g6`, and
starting IPv6 state `six₀`. -/
def hostsOfConfig (c₀ : Config) (gw4 : U32) (e4 : List Cidr4)
    (g4 : List U32) (g6 : List U128) (six₀ : Whole.Six) : Whole.Hosts where
  hostAt held router :=
    RfcFormIpReading.ipHostAt gw4 c₀.hop_limit c₀.mtu c₀.reassembly_timeout_ms c₀.loopback
      (e4.map fun e => (e.address, e.«prefix»)) g4 g6 held router
  six₀ := six₀

/-- The reassembly timeout by `c₀.reassembly_timeout_ms`. -/
def evolvedTimeout (c₀ : Config) : Key → Nat
  | .v4 .. => max 1 c₀.reassembly_timeout_ms.val
  | .v6 .. => 60000

theorem hostsOfConfig_timeout (c₀ : Config) (gw4 : U32) (e4 : List Cidr4)
    (g4 : List U32) (g6 : List U128) (six₀ v : Whole.Six) (k : Key) :
    FictionetSpec.Ip.Host.timeout ((hostsOfConfig c₀ gw4 e4 g4 g6 six₀).now v) k =
      evolvedTimeout c₀ k := by
  cases k <;> rfl

theorem hostsOfConfig_now {c₀ c : Config} {gw4 : U32} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six} {six : Configured6} {v : Whole.Six}
    {room : Nat} (hc : c = { c₀ with gateway4 := gw4, gateway6 := c.gateway6 })
    (hSix : ConfiguredSix six e6 c.gateway6 room v) :
    (hostsOfConfig c₀ gw4 e4 g4 g6 six₀).now v = hostOf c e4 e6 g4 g6 := by
  have hH : HostsOf (hostsOfConfig c₀ gw4 e4 g4 g6 six₀) { c₀ with gateway4 := gw4 } e4 g4 g6 :=
    fun _ _ => rfl
  unfold Whole.Hosts.now
  rw [hH, hSix.held, hSix.defaultRouter, hc]
  unfold hostOf
  rw [← ipHostAt_eq, List.map_map]
  rfl

theorem hostsOf_eq_hostsOfConfig {H : Whole.Hosts} {c₀ : Config} {e4 : List Cidr4}
    {g4 : List U32} {g6 : List U128} (hH : HostsOf H c₀ e4 g4 g6) (v : Whole.Six) :
    H.now v = (hostsOfConfig c₀ c₀.gateway4 e4 g4 g6 H.six₀).now v := by
  unfold Whole.Hosts.now hostsOfConfig
  exact hH v.held v.defaultRouter

/-- Live evolving RFC state for a post-commit IP host: current IPv4 default router,
IPv4 addresses, installed IPv4 and IPv6 static route tables, whether it answers for any
address, the multicast groups it has joined, the IPv4 reassembly timeout, and the
`Whole.State`.

A timeout set is for the reassemblies opened after it: one open already ends by the
timeout it was opened under. `kept4` names those, by key and first clock, with their
timeouts. An IPv4 identification is held by the timeout at the time it was used, so
`leastTimeout4` and `greatestTimeout4`, the smallest and the greatest set so far, bound every
hold from both sides. -/
structure IpEvolvedState where
  anyIp : Bool
  groups4 : List U32
  groups6 : List U128
  timeout4 : U64
  kept4 : List (Key × Nat × U64)
  leastTimeout4 : U64
  greatestTimeout4 : U64
  gateway4 : U32
  addrs4 : List Cidr4
  routes4 : List routes.Route4
  routes6 : List routes.Route6
  q : Whole.State

/-- The settings `c₀` the host was built with, with `any_ip` as it is now, and with the
smallest reassembly timeout set so far. The host's maximum datagram lifetime follows from
that one: an identification is held by the timeout at its use, so after a raise one used
before may come again inside the new timeout. -/
abbrev IpEvolvedState.settings (c₀ : Config) (st : IpEvolvedState) : Config :=
  { c₀ with any_ip := st.anyIp, reassembly_timeout_ms := st.leastTimeout4 }

def IpEvolvedState.hosts (c₀ : Config) (st : IpEvolvedState) : Whole.Hosts :=
  hostsOfConfig (st.settings c₀) st.gateway4 st.addrs4 st.groups4 st.groups6 st.q.six

def IpEvolvedState.hostConfig (c₀ : Config) (st : IpEvolvedState) : HostConfig :=
  (st.hosts c₀).now st.q.six

theorem IpEvolvedState.timeout_eq (c₀ : Config) (st : IpEvolvedState) (k : Key) :
    FictionetSpec.Ip.Host.timeout (st.hostConfig c₀) k = evolvedTimeout (st.settings c₀) k :=
  hostsOfConfig_timeout (st.settings c₀) st.gateway4 st.addrs4 st.groups4 st.groups6 st.q.six st.q.six k

/-- The timeout the reassembly of `k` that began at `first` was opened under. -/
def IpEvolvedState.timeoutOf (st : IpEvolvedState) (k : Key) (first : Nat) : U64 :=
  ((st.kept4.find? fun old => decide (old.1 = k ∧ old.2.1 = first)).map (·.2.2)).getD st.timeout4

/-- How long that reassembly may stay open, in milliseconds: an IPv4 one for its own
timeout, an IPv6 one for sixty seconds (RFC 8200 4.5). -/
def IpEvolvedState.lifetime (st : IpEvolvedState) (k : Key) (first : Nat) : Nat :=
  match k with
  | .v4 .. => (st.timeoutOf k first).val
  | .v6 .. => 60000

/-- An unfinished reassembly was due before `t`, each by its own timeout. -/
def IpEvolvedState.Overdue (st : IpEvolvedState) (t : Nat) : Prop :=
  ∃ k r, (k, r) ∈ st.q.reasm ∧ (¬ ∃ n z, Finished r n z) ∧ r.first + st.lifetime k r.first < t

#print axioms hostsOfConfig_timeout
#print axioms hostsOfConfig_now
#print axioms IpEvolvedState.timeout_eq

end StackGlue.Poll
