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
      obtain ⟨⟨_, _, host, rfl⟩, -⟩ := step
      refine ⟨.of_q, host.gateway4.trans ?_⟩
      cases ev <;> first | rfl | exact absurd trivial (quiet _ _ rfl)
    | routed => obtain ⟨_, _, _, _, _, _, whole, rfl⟩ := step; exact ⟨.of_q, Whole.step_gateway4 whole⟩
    | taken => obtain ⟨_, _, _, _, _, _, _, taken, rfl⟩ := step; exact ⟨.of_q, ipEvolved_takenStep_gateway4 taken⟩
    | routedWrap4 => obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := step; exact absurd trivial (quiet _ _ rfl)
    | routedWrap6 => obtain ⟨_, _, _, _, rfl, _⟩ := step; exact absurd trivial (quiet _ _ rfl)
    | commit => cases setting
    | setting ev =>
      cases ev with
      | anyIp => cases setting
      | group => obtain ⟨_, _, _, rfl⟩ := step; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      | timeout _ ok =>
        obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.1 step
        cases ok <;> exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    | configuredOut => obtain ⟨_, _, _, _, _, rfl⟩ := step; exact ⟨.of_q, rfl⟩
    | configuredOutUnsent => obtain ⟨_, _, _, _, rfl⟩ := step; exact ⟨.of_q, rfl⟩
    | configuredExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact ⟨.of_q, rfl⟩
    | configuredReconfig6 => obtain ⟨_, _, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ := step <;> exact ⟨.of_q, rfl⟩
  | orderedExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact ⟨.of_q, rfl⟩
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

/-- After a log with no Redirect none is stored, the IPv4 routes are those by the default router, and each owed IPv4
message has a hop chosen at an event. -/
structure DefaultHops4 (c₀ : Config) (log : List IpNativeRoutedEv) (st : IpEvolvedState) : Prop where
  stored : ReasmNoRedirect4 st.q
  routes : DefaultRoutes4 st
  hops : OwedHops4 c₀ log st

/-- An address the host holds is none that an event has the host take in. -/
theorem ipNativeRoutedStep_takes_other {ev : Whole.Ev} {address : TakenAddress} (step : IpNativeRoutedStep c₀ st e st')
    (rule : e.rule = some (ev, address)) (a : U32) (held : st.holds4 a = true) :
    address.names4 (natBytes 4 a.val) = false := by
  cases e with
  | evolved e =>
    cases e with
    | taken =>
      cases rule
      obtain ⟨⟨_, _, _, taking, _⟩, -⟩ := step
      unfold TakenAddress.names4
      cases named : address.v4 with
      | none => rfl
      | some own =>
        refine Bool.eq_false_iff.mpr fun same => ?_
        have other := (taking.v4 own named).2
        rw [← beq_iff_eq.mp same, IpEvolvedState.hostConfig_local4, held] at other
        cases other
    | _ => cases rule <;> rfl
  | _ => cases rule

end IpLayerTop
