import StackProofs.Acceptance.OnMemory
import LinkLayer.Top.ArpReads
import LinkLayer.Top.Form.BareIp.Learn
import LinkLayer.Top.Form.Setters.LearnStep
import StackProofs.Effect.Stack.LearnNeighbour4
import StackProofs.Top.Driven.States

/-! # The public neighbour call on the reached Link history

On Ethernet it is the event `directLearn4` at the stack's clock, or nothing. On bare IP the Link writes the
row, no call reads it, and the history goes on as it was. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open _root_.Ip.Calls (IpMemory)
open LinkEffect LinkLayerState
open LinkLayerForm

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {U : Type} {above : Upper U} {u u' : U}

variable {im : IpMemory} {before after : stackOn! lm im} {address : U32} {mac : Std.Array U8 6#usize}
  {c₀ : _root_.Link.Calls.Config} {l : List LinkConfigEv} {h : LinkCrossed}

/-- The call is `Link::learn` at the stack's clock, for a pair the program gives. -/
theorem stack_learn_neighbour4_call {before after : stackOn! lm im} {address : U32} {mac : Std.Array U8 6#usize}
    (ran : Stack.learn_neighbour4 lm.mem im.mem above before u address mac = ok (after, u')) :
    ∃ merged, Link.learn lm.mem before.link address mac before.last_now .Yes .Told = ok (merged, after.link) := by
  obtain ⟨merged, _, _, learned, -, -, rfl⟩ := StackEffect.learn_neighbour4_ran ran
  exact ⟨merged, learned⟩

/-- Read the literal teaching and its lost pairs from the native stack call. -/
theorem stack_learn_neighbour4_with_forget {c₀ : _root_.Link.Calls.Config} {Ahead : lm.State → U64 → List LinkConfigEv → LinkCrossed → Prop}
    (rel : Ahead before.link before.last_now l h)
    (step : LearnStepWithForget (c₀ := c₀) Ahead before.link before.last_now l h address mac)
    (ran : Stack.learn_neighbour4 lm.mem im.mem above before u address mac = ok (after, u')) :
    ∃ events, (after.link = before.link ∧ events = [] ∨
        after.link ≠ before.link ∧ ∃ forgot : List _root_.Link.Calls.Ev,
          events = [.directLearn4 address mac before.last_now] ++ forgot.map .normal ∧
          (∀ e ∈ forgot, ArpForgetShown { after.link with now := before.last_now } e)) ∧
      Ahead after.link before.last_now (l ++ events) h ∧
      (LinkArpTableHeld c₀ { before.link with now := before.last_now } l →
        LinkArpTableHeld c₀ { after.link with now := before.last_now } (l ++ events)) ∧
      (LinkArpRequestsRecorded c₀ { before.link with now := before.last_now } l →
        LinkArpRequestsRecorded c₀ { after.link with now := before.last_now } (l ++ events)) := by
  obtain ⟨held, link, events, learned, _, _, outcome, keepTable, keepRequests⟩ := step
  obtain ⟨_, _, _, again, -, -, rfl⟩ := StackEffect.learn_neighbour4_ran ran
  cases Library.ok_inj (learned.symm.trans again)
  rcases outcome with ⟨same, rfl⟩ | ⟨different, forgot, rfl, lost, updated⟩
  · exact ⟨[], .inl ⟨same, rfl⟩, by rw [List.append_nil, same]; exact rel, keepTable, keepRequests⟩
  · exact ⟨_, .inr ⟨different, forgot, rfl, lost⟩, updated, keepTable, keepRequests⟩

/-- Bare IP: whatever the call wrote, the same history. -/
theorem stack_learn_neighbour4_bareIp {ahead : Prop} (rel : BareIpLogRel ahead c₀ before.link l h)
    (ran : Stack.learn_neighbour4 lm.mem im.mem above before u address mac = ok (after, u')) :
    after.link.now = before.link.now ∧ BareIpLogRel ahead c₀ after.link l h := by
  obtain ⟨merged, link, _, learned, -, -, rfl⟩ := StackEffect.learn_neighbour4_ran ran
  obtain ⟨same, _, _, after⟩ := rel.learn_step learned
  exact ⟨by rw [same], after⟩

#print axioms stack_learn_neighbour4_bareIp

end StackGlue.Poll
