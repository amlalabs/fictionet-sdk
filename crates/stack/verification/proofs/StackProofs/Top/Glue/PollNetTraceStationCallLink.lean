import StackProofs.Top.Glue.PollConfiguredEvolvingLinkLaws
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import StackProofs.Top.Glue.PollEntryIpConfiguredMtu
import StackProofs.Top.Glue.PollEntryIpConfiguredReasmWire
import StackProofs.Effect.Tx.LinkIpChain
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Top.Glue.PollNetTraceLinkStationModelReads
import LinkLayer.Top.Form.Setters.StationAddress

/-! # The station address in the Link relation the constructor picked

The constructor picks one Link relation, by medium and MTU. On Ethernet it is one of
two, and a native configure can leave the Link's clock behind the stack's. A new
station address extends each, and moves no clock. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open LinkLayerState
open LinkLayerForm

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {cfg : _root_.Link.Calls.Config} {mtu : U32} {link : lm.State}
  {target : U64} {l : List LinkConfigEv} {h : List PollLinkEv}

/-- At the Link's clock, with IPv6 and without. -/
theorem configuredLinkRel_set_address (rel : configuredLinkRelForMedium cfg mtu .Ethernet link l h)
    (address : Std.Array U8 6#usize) (individual : _root_.Link.Eth.isGroup (macOf address) = false) :
    configuredLinkRelForMedium cfg mtu .Ethernet (withStationAddress link address)
      (l ++ [setAddressEv address individual]) h := by
  unfold configuredLinkRelForMedium at rel ⊢
  dsimp only at rel ⊢
  by_cases ipv6 : 1280 ≤ mtu.val
  · rw [ite_eq_left ipv6] at rel ⊢
    exact ⟨LinkConfigRel.set_address_step rel.1 address individual, rel.2⟩
  · rw [ite_eq_right ipv6] at rel ⊢
    exact ⟨DisabledV6EthConfigRel.set_address_step rel.1 address individual, rel.2⟩

/-- With the Link's clock behind the stack's. The target clock stays. -/
theorem configuredLinkStage_set_address
    (staged : (configuredLinkStagedClockLaws lm im cfg mtu .Ethernet).Stage link target l h)
    (address : Std.Array U8 6#usize) (individual : _root_.Link.Eth.isGroup (macOf address) = false) :
    (configuredLinkStagedClockLaws lm im cfg mtu .Ethernet).Stage (withStationAddress link address) target
      (l ++ [setAddressEv address individual]) h := by
  by_cases ipv6 : 1280 ≤ mtu.val
  · rw [configuredLinkStage_ethernet ipv6] at staged ⊢
    exact ⟨LinkClockRel.set_address_step staged.1 address individual, staged.2⟩
  · rw [configuredLinkStage_disabledV6 ipv6] at staged ⊢
    exact ⟨⟨staged.1.clock_le, DisabledV6EthConfigRel.set_address_step staged.1.at_target address individual⟩, staged.2⟩

theorem configuredLinkRel_address_at (rel : configuredLinkRelForMedium cfg mtu .Ethernet link l h) :
    LinkAddressAt cfg l link := by
  unfold configuredLinkRelForMedium at rel
  dsimp only at rel
  split at rel
  · exact LinkConfigRel.address_at rel.1
  · exact DisabledV6EthConfigRel.address_at rel.1

theorem configuredLinkStage_address_at
    (staged : (configuredLinkStagedClockLaws lm im cfg mtu .Ethernet).Stage link target l h) :
    LinkAddressAt cfg l link := by
  by_cases ipv6 : 1280 ≤ mtu.val
  · rw [configuredLinkStage_ethernet ipv6] at staged
    exact LinkClockRel.address_at staged.1
  · rw [configuredLinkStage_disabledV6 ipv6] at staged
    have at_ := DisabledV6EthConfigRel.address_at staged.1.at_target
    exact at_

#print axioms configuredLinkRel_set_address
#print axioms configuredLinkStage_set_address
#print axioms configuredLinkRel_address_at
#print axioms configuredLinkStage_address_at

end StackGlue.Poll
