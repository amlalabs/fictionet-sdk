import StackProofs.Top.Glue.PollEntryIpOpenedRuns

/-! A run of events that each have a time keeps the settings of the evolved state: the calls
that change a setting have none. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- `after` has the `any_ip`, the joined groups, the reassembly timeout, the routes as they were set and the RFC state's
loopback setting, timeout and IPv4 default gateway of `before`. -/
structure _root_.IpLayerTop.IpEvolvedState.SameSettings (after before : IpEvolvedState) : Prop where
  anyIp : after.anyIp = before.anyIp
  groups4 : after.groups4 = before.groups4
  groups6 : after.groups6 = before.groups6
  timeout4 : after.timeout4 = before.timeout4
  tables : (after.routes4, after.routes6) = (before.routes4, before.routes6)
  loopback : after.q.loopback = before.q.loopback
  qTimeout4 : after.q.timeout4 = before.q.timeout4
  qGateway4 : after.q.gateway4 = before.q.gateway4

variable {first second third : IpEvolvedState}

theorem _root_.IpLayerTop.IpEvolvedState.SameSettings.trans (later : third.SameSettings second) (earlier : second.SameSettings first) :
    third.SameSettings first :=
  ⟨later.anyIp.trans earlier.anyIp, later.groups4.trans earlier.groups4, later.groups6.trans earlier.groups6,
    later.timeout4.trans earlier.timeout4, later.tables.trans earlier.tables, later.loopback.trans earlier.loopback,
    later.qTimeout4.trans earlier.qTimeout4, later.qGateway4.trans earlier.qGateway4⟩

theorem _root_.IpLayerTop.IpEvolvedState.SameSettings.settings (same : second.SameSettings first) (c₀ : Config) :
    second.settings c₀ = first.settings c₀ := by
  simp only [IpEvolvedState.settings, same.anyIp, same.timeout4]

/-- With the same default router, IPv4 addresses and IPv6 table too, it is the same host. -/
theorem _root_.IpLayerTop.IpEvolvedState.SameSettings.hostConfig (same : second.SameSettings first) {c₀ : Config}
    (gateway : second.gateway4 = first.gateway4) (addrs : second.addrs4 = first.addrs4)
    (six : second.q.six = first.q.six) : second.hostConfig c₀ = first.hostConfig c₀ := by
  let _ := gateway
  simp only [IpEvolvedState.hostConfig, IpEvolvedState.hosts, hostsOfConfig, Whole.Hosts.now, same.groups4,
    same.groups6, addrs, six, same.qGateway4, same.loopback, same.qTimeout4]

theorem ipNativeEvolvedRuns_same {c₀ : Config} {es : List IpEvolvedEv} {st st' : IpEvolvedState}
    (runs : Machines.Rfc.Runs (· = st) (IpEvolvedStep c₀) es st')
    (timed : ∀ e ∈ es, ∃ t, ipEvolvedTime c₀ e = some t) : st'.SameSettings st := by
  induction runs with
  | nil same => subst same; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | snoc _ step ih =>
    obtain ⟨t, now⟩ := timed _ (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨a, b, c, d, e, f, g⟩ := ipEvolvedStep_keeps_settings now step
    exact IpEvolvedState.SameSettings.trans ⟨a, b, c, d, ipEvolvedStep_tables now step, e, f, g⟩
      (ih fun e inside => timed e (List.mem_append_left _ inside))

/-- Two runs of one log read the same host. -/
theorem ipNativeEvolvedRuns_hostConfig_det
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {l : List IpEvolvedEv} {s1 s2 : IpEvolvedState}
    (h1 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l s1) (h2 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l s2) :
    s1.hostConfig c₀ = s2.hostConfig c₀ := by
  obtain ⟨g, a4, -, -, -, -, six, lb, t4, qg⟩ := ipNativeEvolvedRuns_det h1 h2
  obtain ⟨pa, p4, p6, pt⟩ := ipNativeEvolvedRuns_settings h1
  obtain ⟨ra, r4, r6, rt⟩ := ipNativeEvolvedRuns_settings h2
  unfold IpEvolvedState.hostConfig IpEvolvedState.hosts hostsOfConfig IpEvolvedState.settings Whole.Hosts.now
  rw [g, a4, six, lb, t4, qg, pa, ra, p4, r4, p6, r6, pt, rt]

end StackGlue.Poll
