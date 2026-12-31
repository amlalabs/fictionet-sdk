import IpLayer.Top.Runs.RouterTold6
import LinkLayer.Top.Mtu.Ipv6Up
import LinkLayer.Top.RouterListed
import StackProofs.Lemmas.TookMem
import StackProofs.Top.Accept.LinkOctets
import StackProofs.Top.Control.PublicRecord
import StackProofs.Top.Glue.PollNetTraceReached

/-! # IP hears all that Link tells it, in order

What Link's rules tell IP of its own accord, IP's rules take: that a next hop did not answer (`silent_crossed`), and the
parameters of the link (`parameters_crossed`), so that both go by the same last router (`router_crossed`). -/

open Aeneas.Std Machines Machines.Calls
open IpLayerTop StackGlue.Poll LinkLayerForm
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

/-- IP leaves no record of the link's parameters. -/
private theorem parameters_taken (reached : PublicReached p state m) {l : fictionet_interface_packets.LinkParameters} :
    .offered (.Parameters l) ∉ m.ipEvents := by
  intro left
  obtain ⟨past, later, split⟩ := List.append_of_mem left
  obtain ⟨_, _, _, _, _, _, at_⟩ := reached.ipRel.1
  obtain ⟨_, _, log, -, -, busy⟩ := at_.passed.left past _ later split
  obtain ⟨_, _, _, no⟩ := busy fun e inside => reached.covered e (log ▸ List.mem_append_left _ inside)
  exact no

/-- **The parameters that IP took are those that Link told**, in the same order. -/
theorem parameters_crossed (reached : PublicReached p state m) :
    (m.ipLog.flatMap (ipNativeRoutedBelow m.base.ipCfg)).filterMap parametersIn =
      (m.linkLog.flatMap (linkConfigRfc m.base.linkCfg).up).filterMap parametersUp := by
  have link := reached.crossed.lower.lower.up
  rw [m.base.linkRfc] at link
  have same (l : fictionet_interface_packets.LinkParameters) :
      RfcFormIpReading.ipLinkParametersOf l = _root_.Link.Calls.linkParametersOf l := by
    rw [RfcFormIpReading.ipLinkParametersOf, StackAcceptJoin.sixteen_octets]; rfl
  refine (congrArg _ reached.crossed.ip.below).trans ?_
  rw [tookBelow_filterMap (g := fun
    | .record (fictionet_interface_packets.ToIp.Parameters l) => some (RfcFormIpReading.ipLinkParametersOf l)
    | _ => none) (fun _ x => by rcases x with ((_ | _ | _) | _ | _ | _) | _ <;> rfl) (fun _ => ⟨rfl, rfl, rfl⟩) _ _
    fun b left => by cases b <;> first | rfl | exact (parameters_taken reached left).elim]
  refine Eq.trans ?_ (forall₂_filterMap (f := fun
    | .record (fictionet_interface_packets.ToIp.Parameters l) => some (RfcFormIpReading.ipLinkParametersOf l)
    | _ => none) (fun x y read => ?_) link)
  · rw [reached.crossed.lower.linked.up, List.filterMap_map]
    exact List.filterMap_congr fun x _ => by rcases x with (_ | _ | _ | _) | _ <;> rfl
  · rcases x with ((_ | _ | _) | _ | _ | _) | (_ | _ | _ | _) | _ <;> cases read <;>
      first | rfl | exact congrArg some (same _)

/-- **The router that IP heard of last** is the one that Link named last. -/
theorem router_crossed (reached : PublicReached p state m) :
    routerTold (m.ipLog.flatMap (ipNativeRoutedBelow m.base.ipCfg)) = routerNamed m.base.linkCfg m.linkLog :=
  congrArg (·.getLast?.bind (·.router)) (parameters_crossed reached)

end StackAccept
