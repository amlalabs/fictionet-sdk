import UdpLayer.Lemmas.Sim.Prepare

/-! # The settings a call may change

The interface's addresses, the host's other addresses, the sizes and the number of rows (`UdpLiveCfg`), and the
facts `rfc/udp` reads once they are set (`effectiveConfigFacts`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerTop

/-- Mutable live UDP configuration fields that a call may change after `Udp::new`. -/
structure UdpLiveCfg where
  s4 : U32
  s6 : U128
  addrs : UdpEffect.AddressLists
  z4 : Usize
  z6 : Usize
  /-- The rows there are, each a place for one socket. -/
  slotCount : Nat

def UdpLiveCfg.ofCfg (c : Cfg) : UdpLiveCfg :=
  { s4 := c.s4, s6 := c.s6, addrs := c.addrs, z4 := c.z4, z6 := c.z6, slotCount := c.slotCount }

def UdpLiveCfg.withSizes (live : UdpLiveCfg) (z4 z6 : Usize) : UdpLiveCfg :=
  { live with z4 := z4, z6 := z6 }

def cfgWithLive (c₀ : Cfg) : Option UdpLiveCfg → Cfg
  | none => c₀
  | some live =>
      { c₀ with s4 := live.s4, s6 := live.s6, addrs := live.addrs, z4 := live.z4, z6 := live.z6
                slotCount := live.slotCount }

/-- Update `hostAddresses`, `host`, `sendFacts` and `maxPorts` in `Udp.Host.Facts` to live `c`. -/
def factsWithLive (facts₀ : Udp.Host.Facts) (c : Cfg) : Udp.Host.Facts :=
  { facts₀ with hostAddresses := hostAddressesOf c, host := hostViewOf c, sendFacts := sendFactsOf c
                maxPorts := some c.slotCount }

def effectiveConfigFacts (facts₀ : Udp.Host.Facts) (c₀ : Cfg) : Option UdpLiveCfg → Udp.Host.Facts
  | none => facts₀
  | some live => factsWithLive facts₀ (cfgWithLive c₀ (some live))

/-- Immutable base-fact equations satisfied by `Udp.Host.udpLayerFacts` for `c₀`. -/
structure FactsMatchesBase (facts₀ : Udp.Host.Facts) (c₀ : Cfg) : Prop where
  settings : facts₀.settings = { receiveBuffer := some c₀.cap }
  sendBuffer : facts₀.sendBuffer = some c₀.cap
  maxSendOptions : facts₀.maxSendOptions = some 0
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
