import UdpLayer.Top.LayerFacts

/-! # The settings a call may change

The interface's addresses and the host's other addresses (`UdpLiveCfg`), and the facts `rfc/udp` reads once they are set
(`effectiveConfigFacts`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace UdpLayerTop

/-- Mutable live UDP configuration fields that a call may change after `Udp::new`. -/
structure UdpLiveCfg where
  s4 : U32
  s6 : U128
  addrs : UdpEffect.AddressLists

def UdpLiveCfg.ofCfg (c : Cfg) : UdpLiveCfg :=
  { s4 := c.s4, s6 := c.s6, addrs := c.addrs }

def cfgWithLive (c₀ : Cfg) : Option UdpLiveCfg → Cfg
  | none => c₀
  | some live =>
      { c₀ with s4 := live.s4, s6 := live.s6, addrs := live.addrs }

/-- Update `hostAddresses`, `host` and `sendFacts` in `Udp.Host.Facts` to live `c`. -/
def factsWithLive (facts₀ : Udp.Host.Facts) (c : Cfg) : Udp.Host.Facts :=
  { facts₀ with hostAddresses := hostAddressesOf c, host := hostViewOf c, sendFacts := sendFactsOf c }

def effectiveConfigFacts (facts₀ : Udp.Host.Facts) (c₀ : Cfg) : Option UdpLiveCfg → Udp.Host.Facts
  | none => facts₀
  | some live => factsWithLive facts₀ (cfgWithLive c₀ (some live))

/-- Immutable base-fact equations satisfied by `Udp.Host.udpLayerFacts` for `c₀`. -/
structure FactsMatchesBase (facts₀ : Udp.Host.Facts) (c₀ : Cfg) : Prop where
  settings : facts₀.settings = {}
  maxSendOptions : facts₀.maxSendOptions = Udp.Host.udpMaxOptions
  sendTunnelPorts : facts₀.sendTunnelPorts = Udp.noTunnelPorts
  localFragmentation : facts₀.localFragmentation = false
  hostAddresses : facts₀.hostAddresses = hostAddressesOf c₀
  host : facts₀.host = hostViewOf c₀
  sendFacts : facts₀.sendFacts = sendFactsOf c₀

theorem effectiveConfigFacts_sendFacts {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    (live : Option UdpLiveCfg) (h : facts₀.sendFacts = sendFactsOf c₀) :
    (effectiveConfigFacts facts₀ c₀ live).sendFacts = sendFactsOf (cfgWithLive c₀ live) := by
  cases live with | none => exact h | some _ => rfl

end UdpLayerTop
