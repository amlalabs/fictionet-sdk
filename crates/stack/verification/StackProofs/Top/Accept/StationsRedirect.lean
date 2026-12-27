import StackProofs.Acceptance.NextHop
import StackProofs.Top.Glue.PollDeadlineIp
import StackProofs.Top.Glue.PollNetTraceLinkIpv4

/-! # On Ethernet, no Redirect is in force while no frame brought one -/

open Aeneas Aeneas.Std fictionet_core
open IpLayerHost IpLayerTop StackGlue.Poll
open FictionetSpec.Ip

set_option autoImplicit false

namespace StackAccept

/-- What the rules call a Redirect in the data of an IPv4 frame is what the text calls a frame that brings one. -/
theorem isRedirect4_iff_redirects {frame : List U8} (ipv4 : word frame 12 = 0x0800) :
    IsRedirect4 (RfcFormIpReading.ipWire (frame.drop 14)) ↔ Redirects frame := by
  have at_ (i : Nat) : byteAt (RfcFormIpReading.ipWire (frame.drop 14)) i = octet frame (14 + i) := by
    simp only [byteAt, RfcFormIpReading.ipWire, octet, List.getElem?_map, List.getElem?_drop]
    cases frame[14 + i]? <;> rfl
  simp only [IsRedirect4, Redirects, v4Protocol, v4HeaderLen, v4Ihl, at_, ipv4, true_and, Nat.reduceAdd, Nat.add_zero]

/-- On Ethernet, while no frame that came brought a Redirect, no event of a record that took IP's packets takes one. -/
theorem PublicReached.takes_no_redirect {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) (ethernet : m.base.medium = .Ethernet)
    (plain : ∀ frame, .below frame ∈ m.linkEvents → ¬ Redirects frame.bytes.val) {log : List IpNativeRoutedEv}
    (kept : log.flatMap (ipNativeRoutedBelow m.base.ipCfg) = Machines.Calls.tookBelow RfcFormIpReading.ipReading [] m.ipEvents) :
    ∀ ev ∈ log, TakesNoRedirect m.base.ipCfg ev := by
  intro ev logged bytes link shown brings
  have took := List.mem_flatMap_of_mem logged shown
  rw [kept] at took
  obtain ⟨_, _, came, rfl⟩ := mem_tookBelow_ipv4 [] _ took
  obtain ⟨frame, there, ipv4, is⟩ := PublicReached.ipv4_came reached ethernet came
  exact plain frame there ((isRedirect4_iff_redirects ipv4).mp (is ▸ brings))

/-- **At a state public calls reach on Ethernet, IP follows no Redirect while no frame that came brought one.** -/
theorem PublicReached.no_redirect {p : PublicProfile} {state : p.State} {m : PublicModel p} (reached : PublicReached p state m)
    (ethernet : m.base.medium = .Ethernet) (plain : ∀ frame, .below frame ∈ m.linkEvents → ¬ Redirects frame.bytes.val) :
    redirOf state.ifaceState.stack.ip.host = none := by
  obtain ⟨⟨_, _, _, _, _, _, at_⟩, -⟩ := reached.ipRel
  exact at_.noRedirect (PublicReached.takes_no_redirect reached ethernet plain at_.kept.below)

#print axioms PublicReached.no_redirect

end StackAccept
