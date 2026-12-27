import LinkLayer.Top.Mtu.Ipv6Up
import StackProofs.Lemmas.TookMem
import StackProofs.Top.Glue.PollNetTraceReached

/-! # What IP takes from below in a call, Link handed up in it -/

open Machines.Calls StackGlue.Poll IpLayerTop LinkLayerForm FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAcceptJoin

variable {p : PublicProfile} {before after : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)}

/-- **Each input that IP's rules take from below in a call** reads a record that crossed, and a record that Link's rules
handed up in the call reads the same one. -/
theorem below_crossed (before_ : PublicReached p before m) (after_ : PublicReached p after next)
    (follows : m.Follows seen next) {b : Whole.Below}
    (took : b ∈ (PublicObservation.ipSteps seen).flatMap (ipNativeRoutedBelow m.base.ipCfg)) :
    ∃ x sent, b = RfcFormIpReading.ipReading.below sent x ∧
      ∃ up ∈ (PublicObservation.linkSteps seen).flatMap (linkConfigRfc m.base.linkCfg).up,
        _root_.Link.Calls.linkReading.up x.told up := by
  have ip := after_.crossed.ip
  have link := after_.crossed.lower.lower
  have linked := after_.crossed.lower.linked.up
  rw [follows.base, follows.ipLog, follows.ipEvents] at ip
  rw [follows.base, follows.linkLog, follows.linkEvents, m.base.linkRfc] at link
  rw [follows.linkEvents, follows.ipEvents, ups_append, came_append, List.map_append,
    before_.crossed.lower.linked.up] at linked
  have was := before_.crossed.lower.lower
  rw [m.base.linkRfc] at was
  obtain ⟨-, -, gave, -⟩ := was.step link
  change _ ∈ (PublicObservation.ipSteps seen).flatMap
    (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix).below at took
  rw [(before_.crossed.ip.step ip).1] at took
  obtain ⟨x, came_, sent, is⟩ := (mem_tookBelow took).resolve_right (by rintro ⟨_, no | no | no⟩ <;> cases no)
  exact ⟨x, sent, is, LinkMtu.forall₂_mem_left gave (List.append_cancel_left linked ▸ List.mem_map_of_mem came_)⟩

end StackAcceptJoin
