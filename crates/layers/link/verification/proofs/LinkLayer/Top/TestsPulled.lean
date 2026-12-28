import LinkLayer.Top.Form.Tested
import LinkLayer.Top.TestsRest

/-! # A pull does not end a test that is not over

A pull hands IP what waits for it. It leaves the host's addresses as they are when no test of one is over at its time
(`TestsRest.still_tests`), and at time 0 none is (`TestsRest.at_zero`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerForm LinkLayerReady LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop.TestsRest

variable {a b : ArrayLink} {now : U64} {owed : Prop}

/-- A test takes a retransmission interval, so none is over at time 0. -/
theorem at_zero (ready : LinkReady a) (zero : callClock now a = 0) : TestsRest now True a :=
  ⟨ready, fun _ _ _ _ _ _ => by rw [zero]; exact Nat.add_pos_right _ ready.retrans, fun _ _ => trivial⟩

theorem still_tests {answer} (rests : TestsRest now owed a) (run : linkTakes.pull a now = ok (answer, b))
    (tests : TestsAddress a) : TestsAddress b := by
  suffices same : b.nd.own = a.nd.own ∧ b.nd.own_len = a.nd.own_len by
    unfold TestsAddress
    rw [same.1, same.2]
    exact tests
  by_cases quiet : Quiet a now
  · cases (Library.ok_pair_inj ((pull_quiet Mem quiet).symm.trans run)).2
    exact ⟨rfl, rfl⟩
  have swept {mid swept : ArrayLink} (passes : Swept Mem a now mid swept) :
      swept.nd.own = a.nd.own ∧ swept.nd.own_len = a.nd.own_len := by
    have timers := (rests.advance.due_timers_tell (advancedLink_reaches a now) passes.timers).tests
    simp only [testParts, Prod.mk.injEq] at timers
    have kept : swept.nd = mid.nd := by
      have arp := passes.arp
      split at arp
      · exact (fail_due_arp_keeps_parts Mem arp).nd
      · rw [Library.ok_inj arp]
    rw [kept]
    exact ⟨timers.2.1, timers.2.2.1⟩
  have run := (pull_busy Mem quiet).symm.trans run
  cases (pull_owed_effect Mem _ _ _ _).mp run with
  | nothing passes => exact swept passes
  | up =>
    obtain ⟨_, _, _, _, passes, -, -, tells, -, -, nd, -⟩ := pull_owed_up run
    have same := tells.tests
    simp only [testParts, Prod.mk.injEq] at same
    rw [same.2.1, same.2.2.1, nd]
    exact swept passes

#print axioms at_zero
#print axioms still_tests

end LinkLayerTop.TestsRest
