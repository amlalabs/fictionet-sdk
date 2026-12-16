import StackProofs.Top.Glue.PollNativeUnifiedIpSteps
import StackProofs.Top.Glue.PollNativeUnifiedIpOrigin
import StackProofs.Top.Glue.PollNativeRoutedLiftRuns
import StackProofs.Top.Glue.PollEntryIpNativeCapOps

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerSix IpLayerReassemble
open IpLayerV6
open IpLayerBuild (initialWholeState)
open IpLayerReconfig (assigned_configuredOf)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section UnifiedRelation

variable {R MB : Usize}

/-- State-level unified native IP relation over `IpNativeRoutedStep` /
`ipNativeRoutedRfc`, combining `IpNativeUnifiedInv` (`IpNativeRoutedInv` +
`SixCapRel`), IPv4 Redirect cache cleanliness (`noStale4`), IPv6 route-cache
cleanliness (`clean6`), and `< 1280` no-IPv6 preservation (`lt1280NoV6`). -/
structure IpNativeUnifiedAt
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (h : List IpEv)
    (st : IpEvolvedState) : Prop where
  cfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 }
  addrs4Eq : st.addrs4 = e4
  routes4Eq : st.routes4 = r4
  routes6Eq : st.routes6 = r6
  runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) l st
  inv : IpNativeUnifiedInv c e4 e6 r4 r6 st.groups4 st.groups6 s st.q
  noStale4 : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths
  clean6 : IpNativeStaticRoutes6Clean r6 st.q.paths
  lt1280NoV6 : c₀.mtu.val < 1280 → assignedFrom s.host.six 0 = []
  v6_entries : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) st.q.reasm
  kept : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h
  now_eq : s.host.now.val = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest l
  aged : st.q.aged = s.host.now.val

/-- Public existential unified native IP relation over `68..65535`. -/
def IpNativeUnifiedRel
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (h : List IpEv) : Prop :=
  ∃ c e4 e6 r4 r6 st, IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st

theorem IpNativeUnifiedAt.runsInit
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st :=
  runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
    atSt.runs

theorem IpNativeUnifiedAt.hostConfig_eq
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    st.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
  have hSh := @hostsOfConfig_now c₀ c st.gateway4 e4 e6 st.groups4 st.groups6 six₀
    (withShadowSix s e6).host.six (withShadowQSix st.q s.host.six e6).six
    atSt.cfgBase atSt.inv.shadowRouted.six
  have hHeld : st.q.six.held = (shadowQSixOf e6 s.host.six).held := atSt.inv.six.held
  have hDef : st.q.six.defaultRouter = (shadowQSixOf e6 s.host.six).defaultRouter := by
    unfold Whole.Six.defaultRouter shadowQSixOf
    rw [atSt.inv.six.gateway, atSt.inv.six.router]
  unfold Whole.Hosts.now at hSh
  unfold IpEvolvedState.hostConfig IpEvolvedState.hosts Whole.Hosts.now
  rw [atSt.addrs4Eq, hHeld, hDef]
  exact hSh

theorem IpNativeUnifiedAt.mtu_eq_base
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    c.mtu = c₀.mtu := by
  rw [atSt.cfgBase]

theorem IpNativeUnifiedAt.snoc_normal
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {ev : Whole.Ev} {q' : Whole.State}
    (hstep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q ev q') (hnr : ¬ ev.Reconfig) :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
      (l ++ [.evolved (.normal ev)]) { st with q := q' } := by
  refine atSt.runs.snoc ?_
  refine ⟨q', (Whole.hostStep_iff hnr).2 ?_, rfl⟩
  show Whole.Step (st.hostConfig c₀) ipChoices st.q ev q'
  rw [atSt.hostConfig_eq]; exact hstep

/-- On fitting IPv6 states, `IpNativeUnifiedAt` projects back to `IpNativeRoutedAt`. -/
theorem IpNativeUnifiedAt.toRoutedAt_of_fit
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hFit : st.q.six.assigned.length ≤ stackV6Cap s) :
    IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st where
  cfgBase := atSt.cfgBase
  addrs4Eq := atSt.addrs4Eq
  routes4Eq := atSt.routes4Eq
  routes6Eq := atSt.routes6Eq
  runs := atSt.runs
  inv := atSt.inv.toRoutedInv hFit
  clean6 := atSt.clean6
  v6_entries := atSt.v6_entries
  kept := atSt.kept
  now_eq := atSt.now_eq
  aged := atSt.aged

/-- Below the `1280`-byte IPv6 minimum MTU, `IpNativeUnifiedAt` projects
unconditionally to `IpNativeRoutedAt` (distinct from admitted IPv6 overflow at
`≥ 1280`). -/
theorem IpNativeUnifiedAt.toRoutedAt_of_lt_1280
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hLt : c₀.mtu.val < 1280) :
    IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st := by
  have hAss : st.q.six.assigned.length ≤ stackV6Cap s := by
    rw [assigned_configuredOf s.host.six st.q.six atSt.inv.six.configured, List.length_map,
      atSt.lt1280NoV6 hLt]
    exact Nat.zero_le _
  exact atSt.toRoutedAt_of_fit hAss

theorem IpNativeUnifiedRel.toRoutedRel_of_lt_1280
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    (hLt : c₀.mtu.val < 1280) :
    IpNativeRoutedRel c₀ e4₀ g4 g6 six₀ ctor s l h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  exact ⟨c, e4, e6, r4, r6, st, atSt.toRoutedAt_of_lt_1280 hLt⟩

theorem IpNativeUnifiedRel.kept
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel; exact atSt.kept

theorem IpNativeUnifiedRel.egressMtu
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpEgressMtu c₀.mtu s := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  have h := atSt.inv.egressMtu; rw [atSt.mtu_eq_base] at h; exact h

theorem IpNativeUnifiedRel.now_below_max
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    s.host.now.val < U64.max := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel; exact atSt.inv.shadowRouted.nowBelowMax

theorem IpNativeUnifiedRel.clock
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    {now : U64} (hLe : s.host.now.val ≤ callTime now) :
    (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now = callTime now := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  unfold Machines.Rfc.clock
  rw [← atSt.now_eq]
  exact Nat.max_eq_left hLe

theorem IpNativeUnifiedRel.device_mtu_floor_68
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    68 ≤ s.host.config.mtu.val := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  exact atSt.inv.nativeBounds.mtuGe

theorem IpNativeUnifiedRel.v6_transport_from_below
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    {protocol : U8} {datagram : Datagram (Slice U8)}
    (handed : (Ev.up (.record (.Upward (.Transport protocol datagram))) : IpEv) ∈ h)
    {a b : U128} (endpoint : datagram.endpoints = .V6 a b) :
    ∃ (p : Slice U8) (mc : Bool), (Ev.below (ToIp.Packet (.Ipv6 p mc)) : IpEv) ∈ h :=
  ipNativeRouted_kept_v6_transport_from_below rel.kept handed endpoint

theorem IpNativeUnifiedRel.stack_copied_udpSourcesValid
    {c₀ e4₀ g4 g6 six₀ ctor} {source copied : Stack R MB} {l h}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor source.ip l h)
    (hCopy : Stack.copied source = ok copied) :
    StackUdpSourcesValid copied := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  have inv := atSt.inv.shadowRouted
  obtain ⟨s4, reads4, _, take4⟩ := inv.addr4
  obtain ⟨s6, reads6, _, take6⟩ := inv.addr6
  have read4 : s4 = source.ip.host.v4.to_slice := (Library.ok_inj reads4).symm
  have read6 : s6 = source.ip.host.v6.to_slice := (Library.ok_inj reads6).symm
  subst s4; subst s6; rw [Array.val_to_slice] at take4 take6
  have take4' : source.ip.host.v4.val.take source.ip.host.v4_len.val = _ := take4
  have take6' : source.ip.host.v6.val.take source.ip.host.v6_len.val = _ := take6
  have hCfgEq : source.ip.host.config = _ := inv.cfgEq
  exact stack_copied_udpSourcesValid_of_readback (by rw [hCfgEq]; exact inv.anyIpOff)
    (by simpa only [liveAddrs4, take4'] using inv.cfgOk.addrs4_ok)
    (by simpa only [liveAddrs6, take6'] using fun e he => (inv.cfgOk.addrs6_ok e he).2.1) hCopy

theorem IpNativeUnifiedRel.at_live_routes
    {c₀ e4₀ g4 g6 six₀ ctor} {ip₁ ip₂ : StackDriven.IpState R MB} {l h}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor ip₁ l h)
    (hEq : ip₁ = ip₂) :
    ∃ c e4 e6 st,
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 (liveRoutes4 ip₂) (liveRoutes6 ip₂) ip₁ l h st := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  have hr4 : liveRoutes4 ip₂ = r4 := by rw [← hEq]; exact atSt.inv.shadowRouted.routes4Take
  have hr6 : liveRoutes6 ip₂ = r6 := by rw [← hEq]; exact atSt.inv.shadowRouted.routes6Take
  exact ⟨c, e4, e6, st, hr4.symm ▸ hr6.symm ▸ atSt⟩

/-- Constructor seed for `IpNativeUnifiedRel` directly from `InterfaceOf.new`
across the full `68..65535` MTU range. -/
theorem ipNativeUnifiedRel_start_of_iface_new {D : Type}
    (driver : device.Device D) (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource)
    (dev dev' : D) (now : time.Instant) (s : iface.InterfaceOf R MB)
    (hNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev')) :
    ∃ (mtu : Usize) (loopback : Bool),
      s.cx.device_ip_mtu.val = mtu.val ∧ 68 ≤ mtu.val ∧ mtu.val ≤ 65535 ∧
      max 576 mtu.val ≤ s.stack.ip.reasm.data_max.val + 20 ∧
      IpPayloadFitsMtu s.stack.ip ∧ IpEgressMtu mtu s.stack.ip ∧
      let cfg := initStackIpConfig mtu loopback
      let six₀ := RfcFormIpReading.ipSixOf 0#u128 []
      let q₀ := initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
        s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
        (some s.stack.ip.reasm.data_max.val) six₀
      IpNativeUnifiedRel cfg [] [] [] six₀ (fun q => q = q₀) s.stack.ip [] [] := by
  obtain ⟨mtu, loopback, hmtu, hlo, hhi, hroom, hfit, hegr, hrel⟩ :=
    ipNativeRoutedRel_start_of_iface_new driver address linkSources ports dev dev' now s hNew
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := hrel
  have hInit : ipEvolvedStart (initStackIpConfig mtu loopback) [] [] [] (RfcFormIpReading.ipSixOf 0#u128 [])
      (fun q => q = initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
        s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
        (some s.stack.ip.reasm.data_max.val) (RfcFormIpReading.ipSixOf 0#u128 [])) st := by
    have hr := atSt.runs
    generalize hl : ([] : List IpNativeRoutedEv) = l0 at hr
    cases hr with
    | nil h0 => exact h0
    | snoc _ _ => exact absurd hl.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  have hr4 : r4 = [] := atSt.routes4Eq.symm.trans hInit.2.2.1
  have hAssNil : st.q.six.assigned = [] := by rw [hInit.2.2.2.2.2.1]; rfl
  have hAssFromNil : assignedFrom s.stack.ip.host.six 0 = [] := by
    have hMap := assigned_configuredOf s.stack.ip.host.six st.q.six atSt.inv.six.configured
    rw [hAssNil] at hMap
    exact List.map_eq_nil_iff.mp hMap.symm
  exact ⟨mtu, loopback, hmtu, hlo, hhi, hroom, hfit, hegr,
    c, e4, e6, r4, r6, st,
    { cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq
      routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
      runs := atSt.runs
      inv := atSt.inv.toUnified (by rw [hAssNil]; exact Nat.zero_le _)
      noStale4 := Or.inl hr4
      clean6 := atSt.clean6
      lt1280NoV6 := fun _ => hAssFromNil
      v6_entries := atSt.v6_entries, kept := atSt.kept
      now_eq := atSt.now_eq, aged := atSt.aged }⟩

/-- Native IP boundary witness for `IpNativeUnifiedRel`. -/
theorem ipNativeUnifiedBoundaryWitness
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop} :
    IpBoundaryWitness R MB (IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) := by
  apply IpBoundaryWitness.of_ringWf_and_fields
  · rintro _ _ _ ⟨_, _, _, _, _, _, atIp⟩
    exact ipIcmpRingWf_of_owes atIp.inv.shadowRouted.owed
  · rintro _ _ _ deferAt retry ⟨c, e4, e6, r4, r6, st, atIp⟩
    exact ⟨c, e4, e6, r4, r6, st,
      { atIp with inv := atIp.inv.with_retry deferAt retry }⟩
  · rintro s l h ⟨c, e4, e6, r4, r6, st, atIp⟩
    refine ⟨c, e4, e6, r4, r6, st,
      { atIp with inv := atIp.inv.with_failed_v6 0#u64, kept := ?_ }⟩
    by_cases empty : s.failed_v6 = 0#u64
    · simpa [empty] using atIp.kept
    · simpa [empty] using kept_append_failedUp atIp.kept s.failed_v6.val
  · rintro _ _ _ token ⟨c, e4, e6, r4, r6, st, atIp⟩
    exact ⟨c, e4, e6, r4, r6, st,
      { atIp with kept := kept_append_failed atIp.kept token.val rfl }⟩
  · rintro _ _ _ _ token ⟨c, e4, e6, r4, r6, st, atIp⟩
    exact ⟨c, e4, e6, r4, r6, st,
      { atIp with kept := kept_insert_waiting_before_deferred atIp.kept token.val rfl }⟩

end UnifiedRelation

#print axioms ipNativeUnifiedRel_start_of_iface_new
#print axioms IpNativeUnifiedRel.v6_transport_from_below
#print axioms ipNativeUnifiedBoundaryWitness

end StackGlue.Poll
