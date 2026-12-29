import IpLayer.Top.Runs.Addresses
import StackProofs.Top.Glue.PollNativeUnifiedIpSetting

/-! # The settings IP uses are the ones its record says

A record fixes what its events set, so every state that a record can end with has the settings of the native IP
that the record is of. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerHost IpLayerSend IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
  {ctor : FictionetSpec.Ip.Host.Whole.State → Prop} {s : StackDriven.IpState im}

/-- What the calls of a program set is in the native IP `s` as it is in the state `st` of the rules. -/
structure IpInForce (s : StackDriven.IpState im) (st : IpEvolvedState) : Prop where
  anyIp : st.anyIp = s.host.config.any_ip
  timeout4 : st.timeout4 = s.host.config.reassembly_timeout_ms
  addresses4 : st.addrs4 = liveAddrs4 s
  addresses6 : st.q.six.configured.map (·.cidr) = (s.host.six.addresses.val.take s.host.six.len.val).map cidr6Of
  gateway4 : st.gateway4 = liveGateway4 s
  routes4 : st.routes4 = liveRoutes4 s
  routes6 : st.routes6 = liveRoutes6 s

/-- Every state that the record of the native IP can end with has its settings. -/
theorem IpNativeUnifiedRel.in_force {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st) :
    IpInForce s st := by
  obtain ⟨c, e4, e6, r4, r6, st1, at_⟩ := rel
  obtain ⟨gateway4, addresses4, routes4, routes6, _, _, six⟩ := ipNativeRoutedRuns_det runs at_.runsInit
  obtain ⟨anyIp, _, _, timeout4⟩ := ipNativeRoutedRuns_settings runs
  obtain ⟨anyIp1, _, _, timeout1⟩ := ipNativeRoutedRuns_settings at_.runsInit
  have whole := at_.inv
  have config : s.host.config = _ := whole.cfgEq.trans at_.cfgBase
  exact {
    anyIp := (anyIp.trans anyIp1.symm).trans (congrArg (·.any_ip) config).symm
    timeout4 := (timeout4.trans timeout1.symm).trans (congrArg (·.reassembly_timeout_ms) config).symm
    addresses4 := by rw [addresses4, at_.addrs4Eq, whole.live.1]
    addresses6 := by rw [six, at_.inv.six.configured, configuredOf_cidrs]
    gateway4 := by rw [liveGateway4, config, gateway4]
    routes4 := routes4.trans (congrArg Prod.fst at_.tables).symm
    routes6 := routes6.trans (congrArg Prod.snd at_.tables).symm }

end StackGlue.Poll
