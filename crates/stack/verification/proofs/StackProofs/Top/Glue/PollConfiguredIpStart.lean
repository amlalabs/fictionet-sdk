import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import StackProofs.Top.Glue.PollEntryIpConfiguredMtu

/-! IPv4 acquisition, and egress MTUs for evolved IP. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerTop
open FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The evolved relation's configuration invariant imposes the IPv4
minimum on the stored native MTU. -/
theorem IpEvolvedRel.device_mtu_floor
    {config : Config} {v4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six : StartSix} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState im} {log : List IpEvolvedEv} {history : List IpEv}
    (related : IpEvolvedRel config v4 g4 g6 six ctor ip log history) :
    576 ≤ ip.host.config.mtu.val := by
  obtain ⟨c, _, e6, _, _, _, atIp⟩ := related
  rw [atIp.inv.cfgEq]
  have valid := atIp.inv.cfgOk.mtu_ge
  split at valid <;> omega

/-- The evolved relation supplies the current IPv4 and IPv6 output bounds
while retaining the base device MTU. -/
theorem IpEvolvedRel.egressMtu
    {config : Config} {v4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six : StartSix} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState im} {log : List IpEvolvedEv} {history : List IpEv}
    (related : IpEvolvedRel config v4 g4 g6 six ctor ip log history) :
    IpEgressMtu config.mtu ip := by
  have floor := related.device_mtu_floor
  obtain ⟨c, e4, e6, r4, r6, state, atIp⟩ := related
  have fixed : c.mtu = config.mtu := by rw [atIp.cfgBase]
  rw [atIp.inv.cfgEq] at floor
  refine ⟨(congrArg Config.mtu atIp.inv.cfgEq).trans fixed, ?_,
    IpPayloadFitsMtu.of_payloadMax atIp.inv.cfgEq floor atIp.inv.pmax⟩
  rw [← fixed, ← atIp.inv.pmax.mtu6_eq]
  exact atIp.inv.pmax.mtu6_le

#print axioms IpEvolvedRel.device_mtu_floor
#print axioms IpEvolvedRel.egressMtu

end StackGlue.Poll
