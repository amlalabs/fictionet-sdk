import StackProofs.Top.Glue.PollNetTraceReceiveLimitDiscovery
import LinkLayer.Step.Driven.Advance.DisabledV6
import LinkLayer.Top.Form.Ethernet.Clock
import StackProofs.Effect.Tx.Memory
import StackProofs.Top.Driven.Call

/-! The actual receive and its comparison Link reading. Oversized frames keep
the outer device receive and affect only the native Link clock on Ethernet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerDisabledV6Eth LinkLayerBareIp

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

local notation "FrameIn" => fictionet_interface_frames.Wire (Slice U8)
local notation "LinkAnswer" =>
  layer.Arrival (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_frames.Device

/-- The policy decision on the exact input frame and real returned Link. -/
inductive PublicLinkReceive (before : ArrayLink) (now : U64) (frame : FrameIn) :
    LinkAnswer → ArrayLink → Prop
  | fitting {answer : LinkAnswer} {after : ArrayLink}
      (fits : frame.bytes.length ≤ before.receive_limit.val)
      (compared : linkTakes.arrive (unboundedReceive before) now frame =
        ok (answer, unboundedReceive after))
      (kept : after.receive_limit = before.receive_limit) :
      PublicLinkReceive before now frame answer after
  | oversizedIp (over : before.receive_limit.val < frame.bytes.length)
      (medium : before.medium = .Ip) :
      PublicLinkReceive before now frame .Done before
  | oversizedEthernet (over : before.receive_limit.val < frame.bytes.length)
      (medium : before.medium = .Ethernet) :
      PublicLinkReceive before now frame .Done (LinkEffect.advancedLink before (Machines.callNow now))

theorem public_link_receive_of_run {before after : ArrayLink} {now : U64}
    {frame : FrameIn} {answer : LinkAnswer}
    (run : linkTakes.arrive before now frame = ok (answer, after)) :
    PublicLinkReceive before now frame answer after := by
  by_cases over : before.receive_limit.val < frame.bytes.length
  · obtain ⟨rfl, outcome⟩ := public_receive_over_limit over run
    rcases outcome with ⟨medium, rfl⟩ | ⟨medium, rfl⟩
    · exact .oversizedIp over medium
    · exact .oversizedEthernet over medium
  · have fits := Nat.le_of_not_lt over
    obtain ⟨compared, kept⟩ := public_receive_fitting_of_run fits run
    exact .fitting fits compared kept

/-- The Ethernet policy-refusal branch executes precisely the native clock
advance when read on the comparison Link. -/
theorem public_oversized_ethernet_comparison {before after : ArrayLink} {now : U64}
    {frame : FrameIn} {answer : LinkAnswer}
    (medium : before.medium = .Ethernet) (over : before.receive_limit.val < frame.bytes.length)
    (run : linkTakes.arrive before now frame = ok (answer, after)) :
    answer = .Done ∧
      Link.advance Mem (unboundedReceive before) (Machines.callNow now) =
        ok (unboundedReceive after) := by
  obtain ⟨done, outcome⟩ := public_receive_over_limit over run
  rcases outcome with ⟨bare, _⟩ | ⟨_, rfl⟩
  · rw [medium] at bare
    cases bare
  · refine ⟨done, ?_⟩
    rw [LinkEffect.advance_eq]
    rfl

/-- The comparison recovers a reached two-clock Ethernet relation when
the drop's actual native clock advances far enough. Before that it stays at
the same staged model state, with the same crossings and event history. -/
theorem public_oversized_ethernet_clock_relation {c : _root_.Link.Calls.Config}
    {before after : ArrayLink} {target now : U64} {frame : FrameIn} {answer : LinkAnswer}
    {events : List LinkConfigEv} {crossed : LinkCrossed}
    (medium : before.medium = .Ethernet) (over : before.receive_limit.val < frame.bytes.length)
    (run : linkTakes.arrive before now frame = ok (answer, after))
    (reached : LinkClockRel c (unboundedReceive before) target events crossed) :
    answer = .Done ∧
      (LinkClockRel c (unboundedReceive after) target events crossed ∨
        ∃ added : List _root_.Link.Calls.Ev, LinkConfigRel c (unboundedReceive after) (events ++ added.map LinkConfigEv.normal) crossed) := by
  obtain ⟨done, advanced⟩ := public_oversized_ethernet_comparison medium over run
  use done
  by_cases canRecover : target.val ≤ (Machines.callNow (Machines.callNow now)).val
  · obtain ⟨_, added, comparison, _, _, related⟩ := reached.recover_by_advance canRecover
    exact .inr ⟨added, (Library.ok_inj (comparison.symm.trans advanced)) ▸ related⟩
  · obtain ⟨_, comparison, _, related⟩ :=
      reached.advance_below_target_keeps (Nat.lt_of_not_ge canRecover)
    exact .inl ((Library.ok_inj (comparison.symm.trans advanced)) ▸ related)

/-- Reduced-MTU Ethernet performs only the silent clock step for an
oversized frame. Its Link boundary history stays verbatim. -/
theorem public_oversized_disabled_v6_relation {c : _root_.Link.Calls.Config}
    {before after : ArrayLink} {now : U64} {frame : FrameIn} {answer : LinkAnswer}
    {events : List _root_.Link.Calls.Ev} {crossed : LinkCrossed}
    (medium : before.medium = .Ethernet) (over : before.receive_limit.val < frame.bytes.length)
    (run : linkTakes.arrive before now frame = ok (answer, after))
    (reached : DisabledV6EthRel c (unboundedReceive before) events crossed) :
    answer = .Done ∧
      ∃ added, DisabledV6EthRel c (unboundedReceive after) (events ++ added) crossed ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock events (Machines.callNow now)) added ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) events added
          ((_root_.Link.Calls.rfc c).clock events (Machines.callNow now))
          ((_root_.Link.Calls.rfc c).clock events (Machines.callNow now)) := by
  obtain ⟨done, advanced⟩ := public_oversized_ethernet_comparison medium over run
  rw [LinkEffect.advance_eq] at advanced
  have same := Library.ok_inj advanced
  rw [← same]
  exact ⟨done, LinkDriven.advance_keeps_disabled_v6 (Machines.callNow now) reached⟩

/-- Bare IP drops an oversized frame before advancing the Link clock. -/
theorem public_oversized_bare_relation {c : _root_.Link.Calls.Config}
    {before after : ArrayLink} {now : U64} {frame : FrameIn} {answer : LinkAnswer}
    {events : List _root_.Link.Calls.Ev} {crossed : LinkCrossed}
    (medium : before.medium = .Ip) (over : before.receive_limit.val < frame.bytes.length)
    (run : linkTakes.arrive before now frame = ok (answer, after))
    (reached : BareIpRel c (unboundedReceive before) events crossed) :
    answer = .Done ∧ after = before ∧ BareIpRel c (unboundedReceive after) events crossed := by
  obtain ⟨done, outcome⟩ := public_receive_over_limit over run
  rcases outcome with ⟨_, rfl⟩ | ⟨ethernet, _⟩
  · exact ⟨done, rfl, reached⟩
  · rw [medium] at ethernet
    cases ethernet

#print axioms public_link_receive_of_run
#print axioms public_oversized_ethernet_clock_relation
#print axioms public_oversized_disabled_v6_relation
#print axioms public_oversized_bare_relation

end StackGlue.Poll
