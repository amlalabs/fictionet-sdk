import IpLayer.Top.Form.AdmissionView
import IpLayer.Top.Form.Groups
import IpLayer.Top.Form.Reported

/-! The state of the RFC model of an IP host whose addresses, routes and settings change,
and the RFC host it reads as. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- Convert a native IPv4 static route entry into the RFC spec's `StaticRoute4`. -/
def toSpecRoute4 (r : routes.Route4) : StaticRoute4 :=
  ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩

/-- Convert a native IPv6 static route entry into the RFC spec's `StaticRoute6`. -/
def toSpecRoute6 (r : routes.Route6) : StaticRoute6 :=
  ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩

/-- Host family for an IP host whose base parameters come from `c₀` with starting
IPv4 default gateway `gw4`, IPv4 addresses `e4`, multicast groups `g4`/`g6`, and
starting IPv6 state `six₀`, with places for `slots` datagrams in reassembly. The memory of its messages
may grow, and may refuse to: how often it did, a rule of the stack asks. The IPv4 default gateway, the loopback setting and the IPv4
reassembly timeout are the state's (`Whole.Hosts.now`); at the start the gateway is `gw4`
and the others are `c₀`'s. -/
def hostsOfConfig (c₀ : Config) (gw4 : U32) (e4 : List Cidr4)
    (g4 : List U32) (g6 : List U128) (six₀ : Whole.Six) (slots : Nat) : Whole.Hosts where
  hostAt held router gateway4 loopback timeout :=
    RfcFormIpReading.ipHostAt c₀.hop_limit c₀.mtu
      (e4.map fun e => (e.address, e.«prefix»)) g4 g6 held router gateway4 loopback timeout
  six₀ := six₀
  gateway4₀ := RfcFormIpReading.ipGateway4 gw4
  loopback₀ := c₀.loopback
  timeout4₀ := c₀.reassembly_timeout_ms.val
  slots₀ := slots
  grows₀ := True

/-- Live evolving RFC state for a post-commit IP host: current IPv4 default router,
IPv4 addresses, installed IPv4 and IPv6 static route tables, whether it answers for any
address, the multicast groups it has joined, the IPv4 reassembly timeout set now, how many
IPv6 addresses it has places for (fixed when it was made: no step changes it), and the
`Whole.State`. Each open reassembly keeps the deadline it was opened with
(`Reassembly.deadline`), and each IPv4 identification row its own hold, so no older
timeout is kept here. `default4` and `default6` are the places in `routes4` and `routes6` from which
the default routes are tried, and `due` the joins and leaves whose report
has not left, in order (`MulticastCall.reportedLast`). -/
structure IpEvolvedState where
  anyIp : Bool
  groups4 : List U32
  groups6 : List U128
  due : List MulticastCall
  timeout4 : U64
  gateway4 : U32
  addrs4 : List Cidr4
  routes4 : List routes.Route4
  default4 : Nat
  routes6 : List routes.Route6
  default6 : Nat
  places6 : Nat
  q : Whole.State

/-- The routes in the order the host tries them. -/
abbrev IpEvolvedState.tried4 (st : IpEvolvedState) : List routes.Route4 :=
  triedOrder (·.prefix_len) st.default4 st.routes4
abbrev IpEvolvedState.tried6 (st : IpEvolvedState) : List routes.Route6 :=
  triedOrder (·.prefix_len) st.default6 st.routes6

/-- Where the default routes are tried from after the event `ev` at `now`. Only the link's word that a router was silent moves
it; that a lookup ended for another reason does not. -/
def IpEvolvedState.passed4 (st : IpEvolvedState) (now : Nat) : Whole.Ev → Nat
  | .linkUnreachable hop true => passedDefault
      (fun r => decide (r.prefix_len = 0#u8 ∧ r.gateway ≠ 0#u32 ∧ now < r.expires_at.val))
      (fun r => decide (natBytes 4 r.gateway.val = hop)) st.default4 st.routes4
  | _ => st.default4
def IpEvolvedState.passed6 (st : IpEvolvedState) (now : Nat) : Whole.Ev → Nat
  | .linkUnreachable hop true => passedDefault
      (fun r => decide (r.prefix_len = 0#u8 ∧ r.gateway ≠ 0#u128 ∧ now < r.expires_at.val))
      (fun r => decide (natBytes 16 r.gateway.val = hop)) st.default6 st.routes6
  | _ => st.default6

/-- The host after an event that leaves it `q'`. -/
abbrev IpEvolvedState.after (st : IpEvolvedState) (ev : Whole.Ev) (q' : Whole.State) : IpEvolvedState :=
  { st with q := q', default4 := st.passed4 st.q.aged ev, default6 := st.passed6 st.q.aged ev }

/-- The settings `c₀` the host was built with, with `any_ip` and the IPv4 reassembly
timeout as they are now. -/
abbrev IpEvolvedState.settings (c₀ : Config) (st : IpEvolvedState) : Config :=
  { c₀ with any_ip := st.anyIp, reassembly_timeout_ms := st.timeout4 }

def IpEvolvedState.hosts (c₀ : Config) (st : IpEvolvedState) : Whole.Hosts :=
  hostsOfConfig (st.settings c₀) st.gateway4 st.addrs4 st.groups4 st.groups6 st.q.six st.q.slots

def IpEvolvedState.hostConfig (c₀ : Config) (st : IpEvolvedState) : HostConfig :=
  (st.hosts c₀).now st.q

/-- The host as it reads with the IPv6 addresses `addrs6` and the IPv6 router `gateway6`,
all else as the state has it. The check of an IPv6 message reads no Redirect, so none is
named. -/
def IpEvolvedState.reconfigView (c₀ : Config) (st : IpEvolvedState) (addrs6 : Addresses6)
    (gateway6 : U128) : IpAdmissionView where
  config := { st.settings c₀ with gateway4 := st.gateway4, gateway6 := gateway6 }
  addresses4 := st.addrs4
  addresses6 := addrs6
  routes4 := st.routes4
  routes6 := st.routes6
  default4 := st.default4
  default6 := st.default6
  redirect4 := none
  router4 := 0#u32
  stored := ⟨BitVec.ofNat 64 st.q.aged⟩

end IpLayerTop
