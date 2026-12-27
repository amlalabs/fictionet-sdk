import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Glue.PollNativeGivenSetters

/-! # `noRoutes` for one public call

`SettingsAsked.noRoutes`: a list of routes is refused only when it has more than eight, or a route by an
address no router has. The stack refuses these and no other.

`routesRefused` says the clause for one public call, from any state, for every step the call shows
(`StepOf`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- The clause `noRoutes` of `SettingsAsked`, word for word. -/
def RoutesRefused (step : Step) : Prop :=
  ∀ asked, step.call = .routes asked false → 8 < asked.length ∨ ∃ route ∈ asked, NotForRouters route.via_router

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
  exact given_routes_of_refused.mp (set_routes_refused ran)

#print axioms routesRefused

end StackAcceptJoin
