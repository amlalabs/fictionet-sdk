import StackProofs.Top.Glue.PollEntryIpNativeStepSettings
import StackProofs.Top.Glue.PollNativeRoutedLiftRuns

/-! A run of the routed IP rule keeps the settings of the evolved state. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

theorem ipNativeRoutedStep_same {c₀ : Config} {st st' : IpEvolvedState} {ev : IpNativeRoutedEv}
    (step : IpNativeRoutedStep c₀ st ev st') : st'.SameSettings st := by
  cases ev with
  | evolved e =>
    obtain ⟨a, b, c, d, e, f⟩ := ipNativeEvolvedStep_settings step
    exact ⟨a, b, c, d, e, f⟩
  | orderedExpire4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := step
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | routedRedirect4 _ k _ _ _ _ =>
    cases k with
    | none =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ipNativeRoutedRuns_same {c₀ : Config} {es : List IpNativeRoutedEv} {st st' : IpEvolvedState}
    (runs : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st') : st'.SameSettings st := by
  induction runs with
  | nil same => subst same; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | snoc _ step ih => exact (ipNativeRoutedStep_same step).trans ih

/-- The state a run started from has the settings it ends with. -/
theorem ipNativeRoutedRuns_from {c₀ : Config} {Init : IpEvolvedState → Prop} {es : List IpNativeRoutedEv}
    {st' : IpEvolvedState} (runs : Machines.Rfc.Runs Init (IpNativeRoutedStep c₀) es st') :
    ∃ st, Init st ∧ st'.SameSettings st := by
  induction runs with
  | nil init => exact ⟨_, init, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | snoc _ step ih =>
    obtain ⟨st, init, same⟩ := ih
    exact ⟨st, init, (ipNativeRoutedStep_same step).trans same⟩

/-- Two runs of one log read the same host. -/
theorem ipNativeRoutedRuns_hostConfig_det {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32}
    {g6 : List U128} {six₀ : Whole.Six} {l : List IpNativeRoutedEv} {s1 s2 : IpEvolvedState}
    (h1 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l s1) (h2 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l s2) :
    s1.hostConfig c₀ = s2.hostConfig c₀ := by
  obtain ⟨gateway, addrs, _, _, _, _, six⟩ := ipNativeRoutedRuns_det h1 h2
  obtain ⟨i1, ⟨⟨_, a1, b1, c1, d1, _⟩, _⟩, x1⟩ := ipNativeRoutedRuns_from h1
  obtain ⟨i2, ⟨⟨_, a2, b2, c2, d2, _⟩, _⟩, x2⟩ := ipNativeRoutedRuns_from h2
  have any := (x1.anyIp.trans a1).trans (x2.anyIp.trans a2).symm
  have groups4 := (x1.groups4.trans b1).trans (x2.groups4.trans b2).symm
  have groups6 := (x1.groups6.trans c1).trans (x2.groups6.trans c2).symm
  have timeout := (x1.timeout4.trans d1).trans (x2.timeout4.trans d2).symm
  unfold IpEvolvedState.hostConfig IpEvolvedState.hosts IpEvolvedState.settings
  rw [gateway, addrs, six, any, groups4, groups6, timeout]

#print axioms ipNativeRoutedStep_same
#print axioms ipNativeRoutedRuns_hostConfig_det
#print axioms ipNativeRoutedRuns_same

end StackGlue.Poll
