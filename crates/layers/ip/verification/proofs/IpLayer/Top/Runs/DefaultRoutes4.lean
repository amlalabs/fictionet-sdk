import IpLayer.Top.Routed.Inv
import IpLayer.Top.Routed.StaticHop4
import IpLayer.Top.Runs.EndOwes4
import IpLayer.Top.Runs.EvolvedStep
import IpLayer.Top.Runs.NoRedirect4
import IpLayer.Top.Runs.OwedHops4

/-! # The IPv4 routes stay those by the default router

An event that sends nothing, takes no Redirect and is no change of the settings leaves the host's IPv4 side, and learns
no route (`DefaultRoutes4.step`). `DefaultHops4` is what holds of a log with no Redirect. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerHost

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}

theorem ipNativeRoutedStep_host4 (setting : e.settingClock = none) (quiet : SendsNothing e)
    (step : IpNativeRoutedStep c₀ st e st') : SameHost4 st st' ∧ st'.q.gateway4 = st.q.gateway4 := by
  cases e with
  | evolved ev =>
    replace step := step.1
    cases ev with
    | normal ev =>
      obtain ⟨⟨_, _, ⟨_, host, rfl⟩, rfl⟩, -⟩ := step
      refine ⟨.after, host.gateway4.trans ?_⟩
      cases ev <;> first | rfl | exact absurd trivial (quiet _ _ rfl)
    | routed => obtain ⟨_, _, _, _, _, _, ⟨_, whole, rfl⟩, rfl⟩ := step; exact ⟨.after, (Whole.step_gateway4 whole :)⟩
    | taken =>
      obtain ⟨_, _, _, _, _, _, _, ⟨_, taken, rfl⟩, rfl⟩ := step
      exact ⟨.after, (ipEvolved_takenStep_gateway4 taken :)⟩
    | routedWrap4 => obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := step; exact absurd trivial (quiet _ _ rfl)
    | routedWrap6 => obtain ⟨_, _, _, _, rfl, _⟩ := step; exact absurd trivial (quiet _ _ rfl)
    | commit => cases setting
    | setting ev =>
      cases ev with
      | anyIp => cases setting
      | group => obtain ⟨_, rfl⟩ := step; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      | timeout _ ok =>
        obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.1 step
        cases ok <;> exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    | configuredOut => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact ⟨.of_q, rfl⟩
    | configuredOutUnsent => obtain ⟨_, _, _, _, rfl⟩ := step; exact ⟨.of_q, rfl⟩
    | groupOut => obtain ⟨_, _, _, rfl⟩ := step; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    | groupOutUnsent => obtain ⟨_, _, rfl⟩ := step; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    | configuredExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact ⟨.of_q, rfl⟩
    | configuredReconfig6 => obtain ⟨_, _, _, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ := step <;> exact ⟨.of_q, rfl⟩
  | orderedExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact ⟨.of_q, rfl⟩
  | inHost => obtain ⟨_, _, move, rfl⟩ := step.inside; exact ⟨.of_q, (ipEvolved_takenStep_gateway4 move.step :)⟩
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := step; exact ⟨.of_q, rfl⟩
    | some => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step; exact ⟨.of_q, rfl⟩

theorem DefaultRoutes4.step (routes : DefaultRoutes4 st) (stored : ReasmNoRedirect4 st.q) (plain : TakesNoRedirect c₀ e)
    (quiet : SendsNothing e) (setting : e.settingClock = none) (step : IpNativeRoutedStep c₀ st e st') :
    DefaultRoutes4 st' := by
  obtain ⟨⟨-, sameRoutes, sameGateway⟩, inRules⟩ := ipNativeRoutedStep_host4 setting quiet step
  refine ⟨by rw [inRules, sameGateway]; exact routes.gateway, fun entry member four => ?_⟩
  rw [sameRoutes, sameGateway]
  exact routes.learned entry (ipNativeRoutedStep_route4 stored plain quiet step entry member four) four

/-- With no Redirect in force, the IPv4 routes the host remembers are those by the default router. -/
theorem _root_.IpLayerTop.RoutedPaths.default4 {c : Config} {redirect : Option (U32 × U32 × U8 × U32)} {own : U32}
    {q : Whole.State} {r4 : List routes.Route4} (paths : RoutedPaths c redirect own q.paths) (fresh : r4 = [] ∨ NoStaleRoute4 redirect q.paths)
    (none_ : redirect = none) (routes : st.tried4 = r4) (router : c.gateway4 = st.gateway4)
    (gateway : q.gateway4 = RfcFormIpReading.ipGateway4 c.gateway4) : DefaultRoutes4 { st with q := q } := by
  subst none_ routes
  refine ⟨router ▸ gateway, fun entry member four => ?_⟩
  rcases paths.entries4 entry member four with ⟨_, _, _, _, learned, _⟩ | ⟨some_, by_, _⟩
  · cases learned
  · refine ⟨triedOrder_eq_nil.mp (fresh.resolve_right fun fresh => ?_), router ▸ some_, router ▸ by_⟩
    obtain ⟨_, _, _, _, learned, _⟩ := fresh entry member four
    cases learned

/-- After a log with no Redirect none is stored, the IPv4 routes are those by the default router, and each owed IPv4
message has a hop chosen at an event. -/
structure DefaultHops4 (c₀ : Config) (log : List IpNativeRoutedEv) (st : IpEvolvedState)
    (but : List UInt8 → Prop := fun _ => False) : Prop where
  stored : ReasmNoRedirect4 st.q
  routes : DefaultRoutes4 st
  hops : OwedHops4 c₀ log st but

/-- An address the host holds is none that an event has the host take in. -/
theorem ipNativeRoutedStep_takes_other {ev : Whole.Ev} {address : TakenAddress} (step : IpNativeRoutedStep c₀ st e st')
    (rule : e.rule = some (ev, address)) (a : U32) (held : st.holds4 a = true) :
    address.names4 (natBytes 4 a.val) = false := by
  have other {at_ : U64} {p : Option (List UInt8)} (taking : st.Taking c₀ at_ address p) :
      address.names4 (natBytes 4 a.val) = false := by
    unfold TakenAddress.names4
    cases named : address.v4 with
    | none => rfl
    | some own =>
      refine Bool.eq_false_iff.mpr fun same => ?_
      have other := (taking.v4 own named).2
      rw [← beq_iff_eq.mp same, IpEvolvedState.hostConfig_local4, held] at other
      cases other
  cases e with
  | evolved e =>
    cases e with
    | taken =>
      cases rule
      obtain ⟨⟨_, _, _, taking, _⟩, -⟩ := step
      exact other taking
    | normal | routed | routedWrap4 | routedWrap6 | configuredReconfig6 => cases rule; rfl
    | _ => cases rule
  | inHost =>
    cases rule
    obtain ⟨_, _, ⟨-, -, -, -, -, _, taking⟩, -⟩ := step.inside
    exact other taking
  | _ => cases rule

end IpLayerTop
