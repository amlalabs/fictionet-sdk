import StackProofs.Top.Glue.PollEntryIpNativeMinMtuRuns
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import StackProofs.Top.Glue.PollEntryIpConfiguredMtu

/-! What `IpNativeEvolvedRel` says of the link MTU, the sizes IP sends and the clock, at any MTU from 68 octets. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section LinkMtu

variable {im : IpMemory}

/-- The link MTU is 68 octets at least and 65,535 at most. -/
theorem IpNativeEvolvedRel.device_mtu_floor_68
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState im} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) :
    68 ≤ ip.host.config.mtu.val ∧ ip.host.config.mtu.val ≤ 65535 := by
  obtain ⟨_, _, _, _, _, _, atIp⟩ := rel
  rw [atIp.inv.cfgEq]
  exact nativeConfigOk_mtu4_ge_68 atIp.inv.cfgOk

/-- Unconditional native egress MTU & payload bounds across `68..65535`. -/
theorem IpNativeEvolvedRel.egressMtu
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState im} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) :
    IpEgressMtu c₀.mtu ip := by
  obtain ⟨_, _, _, _, _, _, atIp⟩ := rel
  exact IpEgressMtu.of_nativeInv atIp.inv (by rw [atIp.inv.cfgEq, atIp.cfgBase])

theorem IpNativeEvolvedRel.now_below_max
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState im} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) :
    ip.host.now.val < U64.max := by
  obtain ⟨_, _, _, _, _, _, atIp⟩ := rel; exact atIp.inv.nowBelowMax

theorem IpNativeEvolvedRel.kept
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState im} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) :
    Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h := by
  obtain ⟨_, _, _, _, _, _, atIp⟩ := rel; exact atIp.kept

theorem IpNativeEvolvedRel.clock
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState im} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) :
    ip.host.now.val = (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l := by
  obtain ⟨_, _, _, _, _, _, atIp⟩ := rel; exact atIp.now_eq

end LinkMtu

#print axioms IpNativeEvolvedRel.device_mtu_floor_68
#print axioms IpNativeEvolvedRel.egressMtu
#print axioms IpNativeEvolvedRel.now_below_max
#print axioms IpNativeEvolvedRel.kept
#print axioms IpNativeEvolvedRel.clock

end StackGlue.Poll
