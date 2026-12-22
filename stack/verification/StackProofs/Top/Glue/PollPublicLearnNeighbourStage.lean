import StackProofs.Top.Glue.PollConfiguredEvolvingLinkLaws
import StackProofs.Top.Glue.PollConfigureLinkClockRel
import StackProofs.Top.Glue.PollEntryDisabledV6LinkClockLater
import StackProofs.Top.Glue.PollPublicLearnNeighbourModel
import StackProofs.Top.Glue.PollNetTraceReceiveLimitArp

/-! # The public neighbour call, for the Link of any medium

The Link's relation may stand at an earlier clock than the stack's. The call reads the stack's, so
time passes first, with no call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {before after : Stack R MB} {address : U32} {mac : Std.Array U8 6#usize}

/-- The call reads no receive limit. -/
theorem stack_learn_neighbour4_unlimited (ran : Stack.learn_neighbour4 before address mac = ok after) :
    Stack.learn_neighbour4 { before with link := unboundedReceive before.link } address mac =
      ok { after with link := unboundedReceive after.link } := by
  unfold Stack.learn_neighbour4 at ran ⊢
  obtain ⟨⟨merged, link⟩, learned, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  have wide := (unbounded_receive_learn_neighbour learned).1
  exact (congrArg (· >>= _) wide).trans (Std.bind_ok _ _)

/-- The call writes the ARP table, its used count and its hint, and no other field, whatever is in the table. -/
theorem stack_learn_neighbour4_frame (ran : Stack.learn_neighbour4 before address mac = ok after) :
    after = { before with link := { before.link with
        neighbours := after.link.neighbours
        neighbours_used := after.link.neighbours_used
        neighbour_hint := after.link.neighbour_hint } } := by
  unfold Stack.learn_neighbour4 at ran
  obtain ⟨⟨merged, link⟩, learned, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  have kept := ((LinkEffect.learn_effect LinkLayerState.Mem _ _ _ _ _ _ _ _).mp learned).frame
  exact congrArg (fun link => { before with link }) kept

/-- What the call adds to Link's log. On bare IP nothing. On Ethernet first events of Link's own form, which are no
setting; then the pair taught at the stack's clock when the call changed Link, and nothing more when it did not. -/
def LearnShown (medium : Medium) (before after : Stack R MB) (address : U32) (mac : Std.Array U8 6#usize)
    (events : List LinkConfigEv) : Prop :=
  match medium with
  | .Ip => events = []
  | .Ethernet => ∃ own : List _root_.Link.Calls.Ev,
      after.link = before.link ∧ events = own.map .normal ∨
        after.link ≠ before.link ∧ events = own.map .normal ++ [.directLearn4 address mac before.last_now]

theorem LearnShown.of_taught {events : List LinkConfigEv} (own : List _root_.Link.Calls.Ev)
    (taught : after.link = before.link ∧ events = [] ∨
      after.link ≠ before.link ∧ events = [.directLearn4 address mac before.last_now]) :
    LearnShown .Ethernet before after address mac (own.map .normal ++ events) := by
  rcases taught with ⟨same, rfl⟩ | ⟨other, rfl⟩
  · exact ⟨own, .inl ⟨same, List.append_nil _⟩⟩
  · exact ⟨own, .inr ⟨other, rfl⟩⟩

/-- The call moves the Link's history by the events `LearnShown` names, which cross no side. -/
theorem stack_learn_neighbour4_stage {cfg : _root_.Link.Calls.Config} {mtu : U32} {medium : Medium} {target : U64}
    {l : List LinkConfigEv} {h : LinkCrossed}
    (stage : (configuredLinkStagedClockLaws R MB cfg mtu medium).Stage before.link target l h)
    (early : target.val ≤ before.last_now.val) (cap : before.last_now.val < U64.max)
    (ran : Stack.learn_neighbour4 before address mac = ok after) :
    ∃ later events, later.val ≤ before.last_now.val ∧ LearnShown medium before after address mac events ∧
      (configuredLinkStagedClockLaws R MB cfg mtu medium).Stage after.link later (l ++ events) h := by
  cases medium with
  | Ip =>
    obtain ⟨clock, _, rel⟩ := stack_learn_neighbour4_bareIp stage.1 ran
    exact ⟨target, [], early, rfl, by rw [List.append_nil]; exact rel, clock.trans stage.2⟩
  | Ethernet =>
    by_cases six : 1280 ≤ mtu.val
    · rw [configuredLinkStage_ethernet six] at stage ⊢
      obtain ⟨ticks, now_⟩ := stage.later early
      obtain ⟨events, shown, rel⟩ := stack_learn_neighbour4_linkClockRel now_ ran
      exact ⟨before.last_now, _, Nat.le_refl _, .of_taught ticks shown, by rw [← List.append_assoc]; exact rel⟩
    · rw [configuredLinkStage_disabledV6 six] at stage ⊢
      obtain ⟨ticks, now_⟩ := stage.later early cap
      obtain ⟨events, shown, rel⟩ := stack_learn_neighbour4_disabledV6ClockRel now_ ran
      exact ⟨before.last_now, _, Nat.le_refl _, .of_taught ticks shown, by rw [← List.append_assoc]; exact rel⟩

#print axioms stack_learn_neighbour4_unlimited
#print axioms stack_learn_neighbour4_frame
#print axioms stack_learn_neighbour4_stage

end StackGlue.Poll
