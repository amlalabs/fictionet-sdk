import IpLayer.Top.Runs.RouterTold6
import LinkLayer.Lemmas.Nd.InOrder
import LinkLayer.Top.Mtu.Ipv6Up
import StackProofs.Lemmas.TookMem
import StackProofs.Top.Accept.LinkOctets
import StackProofs.Top.Control.PublicRecord
import StackProofs.Top.Glue.PollNetTraceReached

/-! # IP hears all that Link tells it, in order

What Link's rules tell IP of its own accord, IP's rules take: that a next hop did not answer (`silent_crossed`), and the
parameters of the link, so that both go by the same last router (`router_crossed`). -/

open Aeneas.Std Machines Machines.Calls
open IpLayerTop StackGlue.Poll LinkLayerForm LinkLayerNdRecv
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

/-- **A next hop that IP heard did not answer** is one that Link told it of. -/
theorem silent_crossed (reached : PublicReached p state m) {hop : List UInt8}
    (heard : .unreachable hop true ∈ m.ipLog.flatMap (ipNativeRoutedBelow m.base.ipCfg)) :
    .unreachable hop true ∈ m.linkLog.flatMap (linkConfigRfc m.base.linkCfg).up := by
  have link := reached.crossed.lower.lower.up
  rw [m.base.linkRfc] at link
  change _ ∈ m.ipLog.flatMap (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix).below at heard
  rw [reached.crossed.ip.below] at heard
  obtain ⟨x, came_, _, is⟩ := (mem_tookBelow heard).resolve_right (by rintro ⟨_, no | no | no⟩ <;> cases no)
  obtain ⟨up, told, reads⟩ := LinkMtu.forall₂_mem_left link (reached.crossed.lower.linked.up ▸ List.mem_map_of_mem came_)
  rcases x with ((_ | _ | _) | _ | _ | _) | _ <;> try cases is
  injection is with hop_ silent
  subst reads hop_
  have same (a : fictionet_core.addresses.Address) :
      RfcFormIpReading.ipAddrOf a = _root_.Link.Calls.linkAddressOf a := by cases a <;> rfl
  rw [same, silent]
  exact told

/-- **The router that IP heard of last** is the one that Link named last. -/
theorem router_crossed (reached : PublicReached p state m)
    (rise : TimesRise (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) m.ipLog) :
    routerTold (m.ipLog.flatMap (ipNativeRoutedBelow m.base.ipCfg)) =
      lastRouter (m.linkLog.flatMap (linkConfigRfc m.base.linkCfg).up) := by
  have link := reached.crossed.lower.lower.up
  rw [m.base.linkRfc] at link
  have same (l : fictionet_interface_packets.LinkParameters) :
      RfcFormIpReading.ipLinkParametersOf l = _root_.Link.Calls.linkParametersOf l := by
    rw [RfcFormIpReading.ipLinkParametersOf, StackAcceptJoin.sixteen_octets]; rfl
  refine congrArg (fun told : List StackBoundary.LinkParameters => told.getLast?.bind (·.router)) ?_
  change (m.ipLog.flatMap (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix).below).filterMap _ = _
  rw [reached.crossed.ip.below, tookBelow_filterMap (g := fun
    | .record (fictionet_interface_packets.ToIp.Parameters l) => some (RfcFormIpReading.ipLinkParametersOf l)
    | _ => none) (fun _ x => by rcases x with ((_ | _ | _) | _ | _ | _) | _ <;> rfl) (fun _ => ⟨rfl, rfl, rfl⟩) fun b left => ?_]
  · refine Eq.trans ?_ (forall₂_filterMap (f := fun
      | .record (fictionet_interface_packets.ToIp.Parameters l) => some (RfcFormIpReading.ipLinkParametersOf l)
      | _ => none) (fun x y read => ?_) link)
    · rw [reached.crossed.lower.linked.up, List.filterMap_map]
      exact List.filterMap_congr fun x _ => by rcases x with (_ | _ | _ | _) | _ <;> rfl
    · rcases x with ((_ | _ | _) | _ | _ | _) | (_ | _ | _ | _) | _ <;> cases read <;>
        first | rfl | exact congrArg some (same _)
  · obtain ⟨_, _, is⟩ := List.append_of_mem left
    obtain ⟨_, _, -, kept, control, -⟩ := reached.ip_left rise _ _ _ is
    obtain ⟨p, runs⟩ := kept.allowed
    obtain ⟨_, _, -, -, control⟩ := control p runs
    rcases b with (_ | _ | _) | _ | _ | _ <;> first | rfl | exact control.elim

end StackAccept
