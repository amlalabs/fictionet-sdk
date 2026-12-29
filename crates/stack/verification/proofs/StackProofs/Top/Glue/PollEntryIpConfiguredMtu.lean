import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollLayerLiveHistoryParametricCore
import StackProofs.Top.Glue.PollEntryIpConfiguredInv

/-! The native configuration writes preserve the IP MTU and the payload
bounds used by bare-IP egress. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open IpLayerQueue IpLayerSend FictionetSpec.Ip.Host

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}

structure IpEgressMtu (mtu : Usize) (ip : StackDriven.IpState R MB) : Prop where
  device : ip.host.config.mtu = mtu
  ipv6 : IpLayerPmtu.hostMtu6 ip.host ≤ mtu.val
  payload : IpPayloadFitsMtu ip

theorem IpEgressMtu.of_ipInv {mtu : Usize} {ip : StackDriven.IpState R MB}
    {c e4 e6 g4 g6 q}
    (live : IpInv (StackEffect.Tx.ipMem R MB) c e4 e6 g4 g6 ip q)
    (fixed : ip.host.config.mtu = mtu) :
    IpEgressMtu mtu ip := by
  refine ⟨fixed, ?_, IpPayloadFitsMtu.of_ipInv live⟩
  rw [← fixed, live.cfgEq, ← live.pmax.mtu6_eq]
  exact live.pmax.mtu6_le

theorem IpEgressMtu.of_configuredInv {mtu : Usize} {ip : StackDriven.IpState R MB}
    {c e4 e6 r4 r6 g4 g6 q}
    (live : IpConfiguredInv c e4 e6 r4 r6 g4 g6 ip q)
    (fixed : ip.host.config.mtu = mtu) :
    IpEgressMtu mtu ip := by
  have floor := live.bounds.mtuGe
  rw [live.cfgEq] at floor
  refine ⟨fixed, ?_, IpPayloadFitsMtu.of_payloadMax live.cfgEq floor live.pmax⟩
  rw [← fixed, live.cfgEq, ← live.pmax.mtu6_eq]
  exact live.pmax.mtu6_le

/-- The actual cache refresh establishes both output bounds from the
configured device MTU and the IPv6 link MTU. -/
theorem IpConfiguredPostCommit.keeps_ipEgressMtu
    {mtu : Usize} {before out : stackOn! lm R MB}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    (post : IpConfiguredPostCommit before addrs6 addrs6_len routing out)
    (start : IpEgressMtu mtu before.ip) :
    IpEgressMtu mtu out.ip := by
  have fixed := post.aux.mtuEq.trans start.device
  refine ⟨fixed, by rw [post.aux.hostMtu6Eq]; exact start.ipv6, ?_⟩
  have floor4 := post.bounds.mtuGe
  have floor6 := post.bounds.mtu6Ge
  rw [fixed] at floor4
  rw [post.aux.hostMtu6Eq] at floor6
  have cap6 := start.ipv6
  unfold IpPayloadFitsMtu
  rw [post.payloadMax4, post.payloadMax6, fixed, start.device]
  omega

/-- Changing the acquisition flag leaves the egress MTU facts intact. -/
theorem IpEgressMtu.set_acquiring4
    {mtu : Usize} {before after : StackDriven.IpState R MB} {active : Bool}
    (start : IpEgressMtu mtu before)
    (run : Ip.set_acquiring4 (StackEffect.Tx.ipMem R MB) before active = ok after) :
    IpEgressMtu mtu after := by
  cases active <;> cases Library.ok_inj run <;> exact ⟨start.device, start.ipv6, start.payload⟩

#print axioms IpEgressMtu.of_configuredInv
#print axioms IpConfiguredPostCommit.keeps_ipEgressMtu

end StackGlue.Poll
