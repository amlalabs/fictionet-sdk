import StackProofs.Lemmas.TcpHandOff
import StackProofs.Top.Driven.States
import LinkLayer.Top.Form.DeviceMtu
import LinkLayer.Top.Form.DisabledV6.Pull

/-! # What an Ethernet link under MTU 1280 hands to IP

No IPv6 packet, and no IPv6 address resolution. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerDisabledV6Eth LinkDriven LinkEffect

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

/-- `ParametricJoinedBundle.hand₁` for `DisabledV6EthConfigRel c₀`: an IPv6-disabled
Ethernet link never hands an IPv6 packet up to IP (`LinkMtu.no_ipv6_up`), so
`StackTcpHandOff.linkV6Ok deviceMtu` holds unconditionally for any `deviceMtu`. -/
theorem disabledV6EthConfigRel_hands_v6_ok {lm : _root_.Link.Calls.LinkMemory} {c₀ : _root_.Link.Calls.Config}
    (deviceMtu : U32) :
    HandsOff (fun (s : lm.State) h => ∃ l, DisabledV6EthConfigRel c₀ s l h)
      (StackTcpHandOff.linkV6Ok deviceMtu) := by
  rintro s h x ⟨l, cs, body⟩ mem b m rfl
  have hc : c₀.deviceMtu < 1280 := by
    have rel : DisabledV6EthConfigRel c₀ s l h := ⟨cs, body⟩
    exact rel.device_mtu ▸ (disabledV6EthConfigRel_readback rel).2.1
  have hx : Told.record (fictionet_interface_packets.ToIp.Packet
      (fictionet_interface_packets.IpInput.Ipv6 b m)) ∈ ups h :=
    List.mem_filterMap.mpr ⟨_, mem, rfl⟩
  obtain ⟨u, hu, hr⟩ := LinkMtu.forall₂_mem_left body.kept.up hx
  change u = _ at hr
  subst hr
  obtain ⟨ev, hev, hue⟩ := List.mem_flatMap.mp hu
  obtain ⟨l₁, cs₁, cs₂, hrun₁, hst⟩ := LinkMtu.runs_mem body.runs hev
  cases ev with
  | normal e =>
    exact False.elim (LinkMtu.no_ipv6_up hst.1 (linkConfigRuns_off hc hrun₁) hue)
  | directAddress4 _ | directSetIpv4Broadcasts _ | directRequest6 _ _ _ _
  | directSetAddress _ | directLearn4 _ _ _ =>
    simp [linkConfigRfc, Machines.Rfc.ofSteps] at hue

end StackGlue.Poll
