import StackProofs.Top.Glue.PollEntryIpConfiguredSix
import IpLayer.Top.Rfc.Hosts
import IpLayer.Top.Form.State

/-! The state of the RFC model of an IP host whose addresses, routes and settings change,
and the RFC host it reads as. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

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

#print axioms hostsOfConfig_now
#print axioms hostsOf_eq_hostsOfConfig

end StackGlue.Poll
