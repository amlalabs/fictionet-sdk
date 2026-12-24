import IpLayer.Top.Given.Lists
import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Glue.PollNativeGivenSetters

/-! # `noRoutes` for one public call

`SettingsAsked.noRoutes`: a list of routes is refused only when it has more than eight, or a router that
is a group. The stack refuses a list of more than eight and no other, so the first reason is the one of
every refusal.

`routesRefused` says the clause for one public call, from any state, for every step the call shows
(`StepOf`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- The clause `noRoutes` of `SettingsAsked`, word for word. -/
def RoutesRefused (step : Step) : Prop :=
  ∀ asked, step.call = .routes asked false → 8 < asked.length ∨
    ∃ route ∈ asked, isV6 route.via_router = false ∧ valueOf route.via_router / 2 ^ 28 = 14

/-- It is the one of the text. -/
theorem _root_.StackAccept.SettingsAsked.routesRefused {s : Settings} {g : Program} {r more : Records} {step : Step}
    (asked : SettingsAsked s g r step more) : RoutesRefused step := asked.noRoutes

/-- **The clause for one public call.** -/
theorem routesRefused {before after : p.State} (call : PublicCall p before after) {step : Step}
    (shown : StepOf call step) : RoutesRefused step := by
  intro asked said
  rw [shown.said] at said
  cases call <;> simp only [shownBy, ProgramCall.routes.injEq, reduceCtorEq] at said
  rename_i routes answer next ran
  obtain ⟨rfl, rfl⟩ := said
  left
  rcases Nat.lt_or_ge 8 routes.length with long | short
  · exact long
  · obtain ⟨_, taken, -⟩ := (IpGiven.given_routes_of_spec routes).2 short
    cases Library.ok_inj ((set_routes_refused ran).symm.trans taken)

#print axioms routesRefused

end StackAcceptJoin
