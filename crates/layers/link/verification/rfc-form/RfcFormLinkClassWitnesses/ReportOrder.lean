import RfcFormLinkCalls.Step

/-! # What Link owes to IP goes up in the order in which it was owed -/

namespace Link
namespace Calls
namespace ClassWitnesses

open Link.Nd

/-- **A host that tells IP newer link parameters before older ones is refused.** IP would keep the older link MTU. -/
theorem newer_parameters_first_refuted {c : Config} {q q' : State} {old new : StackBoundary.LinkParameters}
    {router : Option Ip6} (differ : old ≠ new) (owed : q.nd.owedUp = [.parameters old, .parameters new]) :
    ¬ Step c q (.up (.parameters new) router) q' :=
  fun ⟨_, queue, _⟩ => differ (Up.parameters.inj (List.cons.inj (owed.symm.trans queue)).1)

example {c : Config} {q : State} {old new : StackBoundary.LinkParameters} (differ : old ≠ new) {router q'} :
    ¬ Step c { q with nd := { q.nd with owedUp := [.parameters old, .parameters new] } } (.up (.parameters new) router) q' :=
  newer_parameters_first_refuted differ rfl

/-- **A host with a full queue of notices may leave out parameters that newer ones replaced.** It has one place, and `first` is in
it. The values change to `middle` and then to `last`: IP is told `first`, then `last`, and nothing more is owed. -/
theorem full_queue_tells_newest {c : Config} {q : State} {first : Up} {middle last : Host.Variables} {router : Option Ip6}
    (ethernet : c.bareIp = false) (one : c.maxOwedUp = some 1) (queued : q.nd.owedUp = [first])
    (selected : q.nd.DefaultRouter router) (real : router ≠ some parametersUntold) :
    let changed := ({ ({ q.nd with vars := middle }.tell c.maxOwedUp router) with vars := last }).tell c.maxOwedUp router
    ∃ q₁ q₂, Step c { q with nd := changed } (.up first router) q₁ ∧
      Step c q₁ (.up (.parameters (last.parameters router)) router) q₂ ∧ q₂.nd.owedUp = [] := by
  have full : ({ ({ q.nd with vars := middle }.tell c.maxOwedUp router) with vars := last }).tell c.maxOwedUp router =
      { q.nd with vars := last, routerTold := some parametersUntold } := by
    simp [NdState.tell, one, queued]
  simp only [full]
  refine ⟨{ q with nd := { q.nd with vars := last, owedUp := [.parameters (last.parameters router)], routerTold := router } },
    { q with nd := { q.nd with vars := last, owedUp := [], routerTold := router } }, ⟨[], queued, ?_⟩, ⟨[], rfl, ?_⟩, rfl⟩
  · simp only [ethernet, one, queued, List.length_singleton, and_self, ↓reduceIte]
    exact ⟨selected, by simp [real, NdState.tell]⟩
  · simp only [ethernet, one, List.length_singleton, and_self, ↓reduceIte]
    exact ⟨selected, trivial⟩

end ClassWitnesses
end Calls
end Link
