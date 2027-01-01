import StackProofs.Top.Glue.PollConfiguredEvolvingLinkLaws
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import StackProofs.Top.Glue.PollEntryIpConfiguredMtu
import StackProofs.Top.Glue.PollEntryIpConfiguredReasmWire
import StackProofs.Effect.Tx.LinkIpChain
import StackProofs.Top.Glue.PollReceivePrep

/-! The constructor-selected Link relation fixes the medium. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open IpLayerTop
open LinkLayerForm

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- The constructor-selected relation fixes Link's medium and supplies Ethernet coherence. -/
theorem configuredLinkRelForMedium_media
    {cfg : _root_.Link.Calls.Config} {deviceMtu : U32} {medium : fictionet_layer_link.Medium}
    {link : lm.State} {log : List LinkConfigEv} {history : List PollLinkEv} {ahead : Prop}
    (related : configuredLinkLogRelForMedium cfg deviceMtu medium ahead link log history) :
    link.medium = medium ∧ (link.medium = .Ethernet → LinkLayerArp.LinkCoherent link) := by
  cases medium with
  | Ip =>
    have bare : BareIpLogRel ahead cfg link log history := related.1
    exact ⟨bare.medium_eq, fun ethernet => by rw [bare.medium_eq] at ethernet; cases ethernet⟩
  | Ethernet =>
    by_cases ipv6 : 1280 ≤ deviceMtu.val
    · rw [configuredLinkLogRelForMedium, ite_eq_left ipv6] at related
      obtain ⟨mediumEq, coherent⟩ := linkConfigRel_linkCoherent related.1
      exact ⟨mediumEq, fun _ => coherent⟩
    · rw [configuredLinkLogRelForMedium, ite_eq_right ipv6] at related
      obtain ⟨⟨_, body⟩, -⟩ := related
      exact ⟨body.inv.shadow.medium, fun _ =>
        LinkLayerArp.LinkCoherent.of_unchanged
          (LinkLayerArp.LinkCoherent.of_stateInv body.inv.shadow) ⟨rfl, rfl, rfl⟩⟩

end StackGlue.Poll
