import LinkLayer.Lemmas.Nd.RoutersLocal
import LinkLayer.Top.Form.Rule

/-! # A router that Link names to IP has a link-local address

`linkConfigRuns_router` says it of every report of Link's parameters. -/

open Machines LinkLayerNdRecv

set_option autoImplicit false

namespace LinkLayerForm

variable {c : _root_.Link.Calls.Config} {log : List LinkConfigEv} {q q' : LinkConfigState} {e : LinkConfigEv}
  {p : StackBoundary.LinkParameters}

/-- The parameters handed up in a step were owed before it. -/
private theorem told_owed (step : LinkConfigStep c q e q') (told : .parameters p ∈ (linkConfigRfc c).up e) :
    .parameters p ∈ q.state.nd.owedUp := by
  cases e with
  | normal e =>
    cases e with
    | up u =>
      cases List.mem_singleton.mp told
      obtain ⟨⟨_, _, owed, -⟩, -⟩ := step
      simp [owed]
    | station e => cases e <;> simp [linkConfigRfc, _root_.Link.Calls.rfc, Rfc.ofSteps] at told
    | _ => simp [linkConfigRfc, _root_.Link.Calls.rfc, Rfc.ofSteps] at told
  | _ => cases told

private theorem routersLocal_step (bound : c.configuredMtuBound = true) (was : RoutersLocal q.state.nd)
    (step : LinkConfigStep c q e q') : RoutersLocal q'.state.nd := by
  cases e with
  | normal | directAddress4 | directRequest6 => exact was.step (c := effectiveConfig c q) bound step.1
  | directSetIpv4Broadcasts | directSetAddress => obtain rfl := step; exact { was with }
  | directLearn4 => obtain ⟨-, rfl⟩ := step; exact { was with }

private theorem linkConfigRuns_local (bound : c.configuredMtuBound = true)
    (runs : Rfc.Runs (· = linkConfigInit c) (LinkConfigStep c) log q) :
    RoutersLocal q.state.nd ∧ ∀ p, .parameters p ∈ log.flatMap (linkConfigRfc c).up → NamesLocal p := by
  induction runs with
  | nil start =>
    subst start
    exact ⟨⟨fun _ is => (by cases is), fun _ is => (by cases is)⟩, fun _ told => (by cases told)⟩
  | snoc _ step ih =>
    refine ⟨routersLocal_step bound ih.1 step, fun p told => ?_⟩
    rw [List.flatMap_append, List.mem_append, List.flatMap_singleton] at told
    exact told.elim (ih.2 p) fun new => ih.1.owed p (told_owed step new)

/-- **A router in the parameters that Link hands up has a link-local address.** -/
theorem linkConfigRuns_router (bound : c.configuredMtuBound = true)
    (runs : Rfc.Runs (· = linkConfigInit c) (LinkConfigStep c) log q)
    (told : .parameters p ∈ log.flatMap (linkConfigRfc c).up) {router : List UInt8} (named : p.router = some router) :
    ∃ a : _root_.Link.Nd.Ip6, a.toList = router ∧ _root_.Link.Nd.isLinkLocal a = true :=
  (linkConfigRuns_local bound runs).2 p told router named

end LinkLayerForm
