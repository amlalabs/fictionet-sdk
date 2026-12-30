import StackProofs.Acceptance.NextHop
import StackProofs.Top.Accept.LinkReads
import StackProofs.Top.Glue.PollDeadlineIp
import StackProofs.Top.Glue.PollNetTraceLinkIpv4

/-! # On Ethernet, no Redirect is in force while no frame brought one -/

open Aeneas Aeneas.Std fictionet_core
open IpLayerHost IpLayerTop StackGlue.Poll
open FictionetSpec.Ip

set_option autoImplicit false

namespace StackAccept

/-- What the rules call a Redirect in the IPv4 packet that a frame carries is what the text calls a frame that brings
one. -/
theorem isRedirect4_iff_redirects {frame packet : List U8}
    (carries : _root_.Link.Eth.carried (frame.map _root_.Link.ofWire) =
      some (_root_.Link.Eth.etherTypeIPv4, packet.map _root_.Link.ofWire)) :
    IsRedirect4 (RfcFormIpReading.ipWire packet) ↔ Redirects frame := by
  simp only [Redirects, carries, Option.some.injEq, Prod.mk.injEq, true_and, exists_eq_left', link_byteAt]
  rfl

/-- On Ethernet, while no frame that came brought a Redirect, no event of a record that took IP's packets takes one: nor does a
packet that stayed inside the host bring one. -/
theorem PublicReached.takes_no_redirect {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) (ethernet : m.base.medium = .Ethernet)
    (plain : ∀ frame, .below frame ∈ m.linkEvents → ¬ Redirects frame.bytes.val) {log : List IpNativeRoutedEv} {was}
    (crossed : StackGlue.Poll.Crossed m.base.ipCfg log was)
    (kept : log.flatMap (ipNativeRoutedBelow m.base.ipCfg) = Machines.Calls.tookBelow RfcFormIpReading.ipReading [] m.ipEvents) :
    ∀ ev ∈ log, TakesNoRedirect m.base.ipCfg ev := by
  refine crossed.takes_no_redirect fun bytes link took brings => ?_
  rw [kept] at took
  obtain ⟨_, _, came, rfl⟩ := mem_tookBelow_ipv4 [] _ took
  obtain ⟨frame, there, carries⟩ := PublicReached.ipv4_came reached ethernet came
  exact plain frame there ((isRedirect4_iff_redirects carries).mp brings)

/-- **At a state public calls reach on Ethernet, IP follows no Redirect while no frame that came brought one.** -/
theorem PublicReached.no_redirect {p : PublicProfile} {state : p.State} {m : PublicModel p} (reached : PublicReached p state m)
    (ethernet : m.base.medium = .Ethernet) (plain : ∀ frame, .below frame ∈ m.linkEvents → ¬ Redirects frame.bytes.val) :
    redirOf state.ifaceState.stack.ip.host = none := by
  obtain ⟨⟨_, _, _, _, _, _, at_⟩, -⟩ := reached.ipRel
  exact at_.redirects.none_ (PublicReached.takes_no_redirect reached ethernet plain at_.control.crossed at_.kept.below)

#print axioms PublicReached.no_redirect

end StackAccept
