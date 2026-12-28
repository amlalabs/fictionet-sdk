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

end StackGlue.Poll
