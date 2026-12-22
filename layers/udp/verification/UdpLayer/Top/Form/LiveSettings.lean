import UdpLayer.Lemmas.Sim.Prepare

/-! # The settings a call may change

The interface's addresses, the host's other addresses and the sizes (`UdpLiveCfg`), and the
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

def UdpLiveCfg.ofCfg (c : Cfg) : UdpLiveCfg :=
  { s4 := c.s4, s6 := c.s6, addrs := c.addrs, z4 := c.z4, z6 := c.z6 }

def UdpLiveCfg.withSizes (live : UdpLiveCfg) (z4 z6 : Usize) : UdpLiveCfg :=
  { live with z4 := z4, z6 := z6 }

def cfgWithLive (c₀ : Cfg) : Option UdpLiveCfg → Cfg
  | none => c₀
  | some live =>
      { c₀ with s4 := live.s4, s6 := live.s6, addrs := live.addrs, z4 := live.z4, z6 := live.z6 }

/-- Update `hostAddresses`, `host`, and `sendFacts` in `Udp.Host.Facts` to live `c`. -/
def factsWithLive (facts₀ : Udp.Host.Facts) (c : Cfg) : Udp.Host.Facts :=
  { facts₀ with hostAddresses := hostAddressesOf c, host := hostViewOf c, sendFacts := sendFactsOf c }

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

theorem factsWithLive_eq_self {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    (hb : FactsMatchesBase facts₀ c₀) : factsWithLive facts₀ c₀ = facts₀ := by
  obtain ⟨_, _, _, _, _, ha, hh, hs⟩ := hb
  cases facts₀; dsimp only [factsWithLive] at ha hh hs ⊢; rw [ha, hh, hs]

theorem factsWithLive_coherent {facts₀ : Udp.Host.Facts} {c₀ c : Cfg}
    (hcoh : facts₀.Coherent) (hb : FactsMatchesBase facts₀ c₀)
    (hcap : c.cap = c₀.cap) (hcfg : CfgOk c) : (factsWithLive facts₀ c).Coherent :=
  factsCoherent_of_cfg hcfg (factsWithLive facts₀ c)
    (by simp [factsWithLive, hb.settings, hcap]) (by simp [factsWithLive, hb.sendBuffer, hcap])
    (by simp [factsWithLive, hb.maxSendOptions]) rfl
    (by simp [factsWithLive, hb.sendTunnelPorts]) (by simp [factsWithLive, hb.localFragmentation])
    rfl rfl hcoh.2.2.2.2.2.1 hcoh.2.2.2.2.2.2.1

theorem effectiveConfigFacts_coherent {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    (live : Option UdpLiveCfg) (hcoh : facts₀.Coherent) (hb : FactsMatchesBase facts₀ c₀)
    (hcfg : CfgOk (cfgWithLive c₀ live)) : (effectiveConfigFacts facts₀ c₀ live).Coherent := by
  cases live with | none => exact hcoh | some lv => exact factsWithLive_coherent hcoh hb rfl hcfg

theorem effectiveConfigFacts_sendFacts {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    (live : Option UdpLiveCfg) (h : facts₀.sendFacts = sendFactsOf c₀) :
    (effectiveConfigFacts facts₀ c₀ live).sendFacts = sendFactsOf (cfgWithLive c₀ live) := by
  cases live with | none => exact h | some _ => rfl

end UdpLayerTop
