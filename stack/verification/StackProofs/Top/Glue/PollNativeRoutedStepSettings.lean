import StackProofs.Top.Glue.PollNativeRoutedLiftRuns

/-! A run of the routed IP rule keeps the settings of the evolved state. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

theorem ipNativeRoutedRuns_same {c₀ : Config} {es : List IpNativeRoutedEv} {st st' : IpEvolvedState}
    (runs : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st') : st'.SameSettings st := by
  induction runs with
  | nil same => subst same; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | snoc _ step ih => exact (ipNativeRoutedStep_settings step).trans ih

/-- Two runs of one log read the same host. -/
theorem ipNativeRoutedRuns_hostConfig_det {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32}
    {g6 : List U128} {six₀ : Whole.Six} {l : List IpNativeRoutedEv} {s1 s2 : IpEvolvedState}
    (h1 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l s1) (h2 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l s2) :
    s1.hostConfig c₀ = s2.hostConfig c₀ := by
  obtain ⟨gateway, addrs, _, _, _, _, six⟩ := ipNativeRoutedRuns_det h1 h2
  obtain ⟨a1, b1, c1, d1, _⟩ := ipNativeRoutedRuns_settings h1
  obtain ⟨a2, b2, c2, d2, _⟩ := ipNativeRoutedRuns_settings h2
  unfold IpEvolvedState.hostConfig IpEvolvedState.hosts IpEvolvedState.settings
  rw [gateway, addrs, six, a1, a2, b1, b2, c1, c2, d1, d2]

#print axioms ipNativeRoutedRuns_hostConfig_det
#print axioms ipNativeRoutedRuns_same

end StackGlue.Poll
