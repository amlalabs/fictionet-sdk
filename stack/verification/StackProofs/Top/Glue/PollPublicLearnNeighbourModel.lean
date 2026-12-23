import StackProofs.Effect.Stack.LearnNeighbour4
import StackProofs.Top.Glue.PollPublicLearnNeighbourNoV6
import StackProofs.Top.Glue.PollBareIpArpTableLearn
import StackProofs.Top.Glue.PollEntryBareIpConfigRel
import StackProofs.Top.Glue.PollEntryDisabledV6LinkClock

/-! # The public neighbour call on the reached Link history

On Ethernet it is the event `directLearn4` at the stack's clock, or nothing. On bare IP the Link writes the
row, no call reads it, and the history goes on as it was. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkEffect LinkLayerState
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {U : Type} {above : Upper U} {u u' : U}

variable {R MB : Usize} {before after : Stack R MB} {address : U32} {mac : Std.Array U8 6#usize}
  {c₀ : _root_.Link.Calls.Config} {l : List LinkConfigEv} {h : LinkCrossed}

/-- The event crosses no side of the Link. -/
private theorem kept_learn {reading} {cs next : LinkConfigState} {clock : U64}
    (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (kept : Machines.Calls.Kept (linkConfigRfc c₀) reading l h)
    (step : LinkConfigStep c₀ cs (.directLearn4 address mac clock) next) :
    Machines.Calls.Kept (linkConfigRfc c₀) reading (l ++ [.directLearn4 address mac clock]) h where
  allowed := ⟨next, .snoc runs step⟩
  below := by simpa [List.flatMap_append, linkConfigRfc, Machines.Rfc.ofSteps] using kept.below
  above := by simpa [List.flatMap_append, linkConfigRfc, Machines.Rfc.ofSteps] using kept.above
  up := by simpa [Machines.Rfc.madeUp, List.flatMap_append, linkConfigRfc, Machines.Rfc.ofSteps] using kept.up
  down := by simpa [Machines.Rfc.madeDown, List.flatMap_append, linkConfigRfc, Machines.Rfc.ofSteps] using kept.down

/-- Ethernet with IPv6: the pair taught when the call changed Link, nothing when it did not. -/
theorem stack_learn_neighbour4_linkClockRel (rel : LinkClockRel c₀ before.link before.last_now l h)
    (ran : Stack.learn_neighbour4 above before u address mac = ok (after, u')) :
    ∃ events, (after.link = before.link ∧ events = [] ∨
        after.link ≠ before.link ∧ events = [.directLearn4 address mac before.last_now]) ∧
      LinkClockRel c₀ after.link before.last_now (l ++ events) h := by
  obtain ⟨cs, body⟩ := rel
  by_cases same : after.link = before.link
  · exact ⟨[], .inl ⟨same, rfl⟩, cs, by rw [List.append_nil, same]; exact body⟩
  rcases stack_learn_neighbour4_link body ran with unchanged | ⟨clock, facts⟩
  · exact absurd unchanged same
  · have step : LinkConfigStep c₀ cs (.directLearn4 address mac before.last_now)
        { cs with state := taughtState cs.state address mac before.last_now } :=
      ⟨body.at_target.inv.clock_eq.symm, rfl⟩
    exact ⟨_, .inr ⟨same, rfl⟩, _, by rw [clock]; exact body.clock_le, {
      runs := .snoc body.at_target.runs step
      kept := kept_learn body.at_target.runs body.at_target.kept step
      inv := facts.inv
      solicit_at := facts.solicit_at
      cap_fresh := facts.cap_fresh
      quiet := facts.quiet
      ns_late := facts.ns_late
      quiet_next := facts.quiet_next }⟩

/-- Ethernet without IPv6: the pair taught when the call changed Link, nothing when it did not. -/
theorem stack_learn_neighbour4_disabledV6ClockRel (rel : DisabledV6EthClockRel c₀ before.link before.last_now l h)
    (ran : Stack.learn_neighbour4 above before u address mac = ok (after, u')) :
    ∃ events, (after.link = before.link ∧ events = [] ∨
        after.link ≠ before.link ∧ events = [.directLearn4 address mac before.last_now]) ∧
      DisabledV6EthClockRel c₀ after.link before.last_now (l ++ events) h := by
  obtain ⟨early, cs, body⟩ := rel
  by_cases same : after.link = before.link
  · exact ⟨[], .inl ⟨same, rfl⟩, by rw [same]; exact early, cs, by rw [List.append_nil, same]; exact body⟩
  rcases stack_learn_neighbour4_disabledV6 body.inv ran with unchanged | ⟨clock, inv⟩
  · exact absurd unchanged same
  · have step : LinkConfigStep c₀ cs (.directLearn4 address mac before.last_now)
        { cs with state := taughtState cs.state address mac before.last_now } :=
      ⟨body.inv.shadow.clock_eq.symm, rfl⟩
    exact ⟨_, .inr ⟨same, rfl⟩, by rw [clock]; exact early, _, {
      runs := .snoc body.runs step
      kept := kept_learn body.runs body.kept step
      inv := inv }⟩

/-- Bare IP: whatever the call wrote, the same history, and the two Links are twins: `BareTwins` has
that each later call answers alike from both. -/
theorem stack_learn_neighbour4_bareIp (rel : BareIpConfigRel c₀ before.link l h)
    (ran : Stack.learn_neighbour4 above before u address mac = ok (after, u')) :
    after.link.now = before.link.now ∧ BareTwins before.link after.link ∧ BareIpConfigRel c₀ after.link l h := by
  obtain ⟨merged, link, ip, learned, -, -, rfl⟩ := StackEffect.learn_neighbour4_ran ran
  obtain ⟨cs, body⟩ := rel
  obtain ⟨twins, inv, used⟩ := bareIpInv_learn body.inv body.used_le learned
  exact ⟨by rw [twins.same], twins, cs, body.runs, body.kept, inv, used⟩

#print axioms stack_learn_neighbour4_linkClockRel
#print axioms stack_learn_neighbour4_disabledV6ClockRel
#print axioms stack_learn_neighbour4_bareIp

end StackGlue.Poll
