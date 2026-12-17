import StackProofs.Top.Glue.PollEntryIpOpenedRuns

/-! A run of events that each have a time keeps the settings of the evolved state: the calls
that change a setting have none. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- `after` has the `any_ip`, the joined groups and the reassembly timeouts of `before`. -/
structure IpEvolvedState.SameSettings (after before : IpEvolvedState) : Prop where
  anyIp : after.anyIp = before.anyIp
  groups4 : after.groups4 = before.groups4
  groups6 : after.groups6 = before.groups6
  timeout4 : after.timeout4 = before.timeout4
  kept4 : after.kept4 = before.kept4
  leastTimeout4 : after.leastTimeout4 = before.leastTimeout4
  greatestTimeout4 : after.greatestTimeout4 = before.greatestTimeout4

namespace IpEvolvedState.SameSettings

variable {first second third : IpEvolvedState}

theorem trans (later : third.SameSettings second) (earlier : second.SameSettings first) :
    third.SameSettings first :=
  ⟨later.anyIp.trans earlier.anyIp, later.groups4.trans earlier.groups4, later.groups6.trans earlier.groups6,
    later.timeout4.trans earlier.timeout4, later.kept4.trans earlier.kept4,
    later.leastTimeout4.trans earlier.leastTimeout4, later.greatestTimeout4.trans earlier.greatestTimeout4⟩

theorem settings (same : second.SameSettings first) (c₀ : Config) :
    second.settings c₀ = first.settings c₀ := by
  simp only [IpEvolvedState.settings, same.anyIp, same.leastTimeout4]

/-- With the same default router, IPv4 addresses and IPv6 table too, it is the same host. -/
theorem hostConfig (same : second.SameSettings first) {c₀ : Config}
    (gateway : second.gateway4 = first.gateway4) (addrs : second.addrs4 = first.addrs4)
    (six : second.q.six = first.q.six) : second.hostConfig c₀ = first.hostConfig c₀ := by
  simp only [IpEvolvedState.hostConfig, IpEvolvedState.hosts, same.settings c₀, same.groups4, same.groups6,
    gateway, addrs, six]

end IpEvolvedState.SameSettings

theorem ipNativeEvolvedRuns_same {c₀ : Config} {es : List IpEvolvedEv} {st st' : IpEvolvedState}
    (runs : Machines.Rfc.Runs (· = st) (IpNativeEvolvedStep c₀) es st')
    (timed : ∀ e ∈ es, ∃ t, ipEvolvedTime c₀ e = some t) : st'.SameSettings st := by
  induction runs with
  | nil same => subst same; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | snoc _ step ih =>
    obtain ⟨t, now⟩ := timed _ (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨a, b, c, d, e, f⟩ := ipNativeEvolvedStep_keeps_settings now step
    exact IpEvolvedState.SameSettings.trans ⟨a, b, c, d, e, f, ipNativeEvolvedStep_greatest step⟩
      (ih fun e inside => timed e (List.mem_append_left _ inside))

/-- Two runs of one log read the same host. -/
theorem ipNativeEvolvedRuns_hostConfig_det
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {l : List IpEvolvedEv} {s1 s2 : IpEvolvedState}
    (h1 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l s1) (h2 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l s2) :
    s1.hostConfig c₀ = s2.hostConfig c₀ := by
  have same := ipNativeEvolvedRuns_det h1 h2
  obtain ⟨pa, p4, p6, _, _, pl⟩ := ipNativeEvolvedRuns_settings h1
  obtain ⟨ra, r4, r6, _, _, rl⟩ := ipNativeEvolvedRuns_settings h2
  unfold IpEvolvedState.hostConfig IpEvolvedState.hosts IpEvolvedState.settings
  rw [same.1, same.2.1, same.2.2.2.2.2.2, pa, ra, p4, r4, p6, r6, pl, rl]

#print axioms IpEvolvedState.SameSettings.hostConfig
#print axioms ipNativeEvolvedRuns_hostConfig_det
#print axioms ipNativeEvolvedRuns_same

end StackGlue.Poll
