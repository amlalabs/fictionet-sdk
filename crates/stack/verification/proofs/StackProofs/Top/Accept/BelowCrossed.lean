import LinkLayer.Top.Mtu.Ipv6Up
import StackProofs.Lemmas.TookMem
import StackProofs.Top.Glue.PollNetTraceIpUnit
import StackProofs.Top.Glue.PollNetTraceReached

/-! # What IP takes in a call

What it takes from below, Link handed up in the call, and it takes or leaves all that Link handed up. A request it takes is one a transport made in it. -/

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

/-- **Each record that Link's rules hand up in a call**, IP's rules take in it, or IP left it. -/
theorem up_crossed (before_ : PublicReached p before m) (after_ : PublicReached p after next)
    (follows : m.Follows seen next) {up : _root_.Link.Calls.Up}
    (handed : up ∈ (PublicObservation.linkSteps seen).flatMap (linkConfigRfc m.base.linkCfg).up) :
    ∃ x, _root_.Link.Calls.linkReading.up x.told up ∧
      ((∃ sent, RfcFormIpReading.ipReading.below sent x ∈
        (PublicObservation.ipSteps seen).flatMap (ipNativeRoutedBelow m.base.ipCfg)) ∨
          ∃ b, x = .record b ∧ .offered b ∈ next.ipEvents) := by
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
  obtain ⟨_, given, reads⟩ := LinkMtu.forall₂_mem_left gave.flip handed
  obtain ⟨x, came_, rfl⟩ := List.mem_map.mp (List.append_cancel_left linked ▸ given)
  refine ⟨x, reads, ?_⟩
  have took := (before_.crossed.ip.step ip).1
  change (PublicObservation.ipSteps seen).flatMap (ipNativeRoutedBelow m.base.ipCfg) = _ at took
  rw [took, follows.ipEvents]
  exact (mem_tookBelow_of_came came_).imp id (.imp fun _ => .imp_right (List.mem_append_right _))

/-- **Where no transport asked IP to send**, no event of IP's rules is a request to send. -/
theorem no_request_above (before_ : PublicReached p before m) (after_ : PublicReached p after next)
    (follows : m.Follows seen next) (unasked : PublicUnasked m next) {e : IpLayerTop.IpNativeRoutedEv}
    (here : e ∈ PublicObservation.ipSteps seen) {request : Whole.SendRequest} :
    .request request ∉ ipNativeRoutedAbove m.base.ipCfg e := by
  intro asked
  obtain ⟨more, events, none_⟩ := unasked
  have ip := after_.crossed.ip
  rw [follows.base, follows.ipLog, events] at ip
  have took : _ ∈ (PublicObservation.ipSteps seen).flatMap (ipNativeRoutedAbove m.base.ipCfg) :=
    List.mem_flatMap.mpr ⟨e, here, asked⟩
  change _ ∈ (PublicObservation.ipSteps seen).flatMap
    (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix).above at took
  rw [(before_.crossed.ip.step ip).2.1] at took
  obtain ⟨x, above, _, is⟩ := (mem_tookAbove took).resolve_right nofun
  cases x with
  | request => exact none_.2 _ (mem_aboves.mp above)
  | unit => cases is
  | call asked => cases asked <;> cases is
  | refusal why =>
    cases why with
    | Refused => cases is
    | Neither up => cases up with
      | Upward up => cases up <;> cases is
      | ProbeDue => cases is

end StackAcceptJoin
