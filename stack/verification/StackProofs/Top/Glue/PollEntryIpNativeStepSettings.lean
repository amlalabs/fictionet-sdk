import StackProofs.Top.Glue.PollEntryIpNativeMinMtuRuns

/-! A run that configures nothing keeps the settings of the evolved state. -/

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

namespace IpEvolvedState.SameSettings

variable {first second third : IpEvolvedState}

theorem trans (later : third.SameSettings second) (earlier : second.SameSettings first) :
    third.SameSettings first :=
  ⟨later.anyIp.trans earlier.anyIp, later.groups4.trans earlier.groups4, later.groups6.trans earlier.groups6,
    later.timeout4.trans earlier.timeout4, later.kept4.trans earlier.kept4,
    later.leastTimeout4.trans earlier.leastTimeout4⟩

theorem settings (same : second.SameSettings first) (c₀ : Config) :
    second.settings c₀ = first.settings c₀ := by
  simp only [IpEvolvedState.settings, same.anyIp, same.timeout4]

/-- With the same default router, IPv4 addresses and IPv6 table too, it is the same host. -/
theorem hostConfig (same : second.SameSettings first) {c₀ : Config}
    (gateway : second.gateway4 = first.gateway4) (addrs : second.addrs4 = first.addrs4)
    (six : second.q.six = first.q.six) : second.hostConfig c₀ = first.hostConfig c₀ := by
  simp only [IpEvolvedState.hostConfig, IpEvolvedState.hosts, same.settings c₀, same.groups4, same.groups6,
    gateway, addrs, six]

end IpEvolvedState.SameSettings

theorem ipNativeEvolvedRuns_same {c₀ : Config} {es : List IpEvolvedEv} {st st' : IpEvolvedState}
    (runs : Machines.Rfc.Runs (· = st) (IpNativeEvolvedStep c₀) es st') : st'.SameSettings st := by
  induction runs with
  | nil same => subst same; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | snoc _ step ih =>
    obtain ⟨a, b, c, d, e, f⟩ := ipNativeEvolvedStep_settings step
    exact IpEvolvedState.SameSettings.trans ⟨a, b, c, d, e, f⟩ ih

#print axioms IpEvolvedState.SameSettings.hostConfig
#print axioms ipNativeEvolvedRuns_same

end StackGlue.Poll
