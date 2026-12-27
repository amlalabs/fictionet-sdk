import StackProofs.Top.Glue.PollNativeRoutedLiftRuns

/-! A run of the routed IP rule whose events each have a time keeps the settings of the
evolved state. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

theorem ipNativeRoutedRuns_same {c₀ : Config} {es : List IpNativeRoutedEv} {st st' : IpEvolvedState}
    (runs : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st')
    (timed : ∀ e ∈ es, ∃ t, ipNativeRoutedTime c₀ e = some t) : st'.SameSettings st := by
  induction runs with
  | nil same => subst same; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | snoc _ step ih =>
    obtain ⟨t, now⟩ := timed _ (List.mem_append_right _ (List.mem_singleton_self _))
    exact (ipNativeRoutedStep_keeps_settings now step).trans
      (ih fun e inside => timed e (List.mem_append_left _ inside))

/-- Two runs of one log read the same host. -/
theorem ipNativeRoutedRuns_hostConfig_det {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32}
    {g6 : List U128} {six₀ : StartSix} {l : List IpNativeRoutedEv} {s1 s2 : IpEvolvedState}
    (h1 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l s1) (h2 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l s2) :
    s1.hostConfig c₀ = s2.hostConfig c₀ := by
  obtain ⟨_, addrs, _, _, _, _, six, lb, t4, gw4⟩ := ipNativeRoutedRuns_det_all h1 h2
  obtain ⟨_, b1, c1, _⟩ := ipNativeRoutedRuns_settings h1
  obtain ⟨_, b2, c2, _⟩ := ipNativeRoutedRuns_settings h2
  unfold IpEvolvedState.hostConfig IpEvolvedState.hosts IpEvolvedState.settings hostsOfConfig Whole.Hosts.now
  rw [addrs, six, lb, t4, gw4, b1, b2, c1, c2]

end StackGlue.Poll
