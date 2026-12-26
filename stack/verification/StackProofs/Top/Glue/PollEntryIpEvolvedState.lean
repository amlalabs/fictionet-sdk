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

theorem hostsOfConfig_now {c₀ c : Config} {gw4 : U32} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six} {six : Configured6} {q : Whole.State}
    {room slots : Nat} (hc : c = { c₀ with gateway4 := gw4, gateway6 := c.gateway6 })
    (hSix : ConfiguredSix six e6 c.gateway6 room q.six)
    (hg : q.gateway4 = RfcFormIpReading.ipGateway4 gw4)
    (hl : q.loopback = c.loopback) (ht : q.timeout4 = c.reassembly_timeout_ms.val) :
    (hostsOfConfig c₀ gw4 e4 g4 g6 six₀ slots).now q = hostOf c e4 e6 g4 g6 :=
  hostsOf_now_of (c₀ := { c₀ with gateway4 := gw4 }) (fun _ _ _ _ _ => rfl)
    (by unfold GatewayOf; rw [hc]) hSix.held hSix.networks
    hSix.configured hSix.defaultRouter
    (hg.trans (congrArg (fun c' => RfcFormIpReading.ipGateway4 (Config.gateway4 c')) hc).symm) hl ht

#print axioms hostsOfConfig_now

end StackGlue.Poll
