import StackProofs.Top.Glue.PollEntryIpNativeCapInv
import StackProofs.Top.Glue.PollEntryIpReconfigRecheck

/-! # Capacity-aware `Parameters` and `Address` arrival proofs (zero `SixFitBounds`)

Proves the `ToIp.Parameters` and `ToIp.Address` (all 5 `AddressReport`
constructors) arrival branches over `IpNativeCapEvolvedRel` with zero
`SixFitBounds`, retaining native return, `Hands`, held delivery, refusals,
`At`, and `OnTime` clock receipts, plus weakened-premise corollaries on the
existing `IpNativeEmptyRoutesRel`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerSix IpLayerDropTo IpLayerReconfig
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 3: Full `Parameters` and `Address` arrival proofs (zero `SixFitBounds`) -/

section CapArrivalNotices

variable {R MB : Usize}

/-- Arrival postcondition on `IpNativeCapEvolvedRel`, retaining exact native
return, `Hands`, held delivery (`HeldThen`), refusals, `controlOnly`, `At`, and
`OnTime` clock receipts. -/
def IpNativeCapEvolvedArrives
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv)
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8)) : Prop :=
  let m := ipTakes R MB
  let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  let Rel := IpNativeCapEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
  ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands RfcFormIpReading.ipBack b a ∧
    ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      (a = .Held → HeldThen m r RfcFormIpReading.ipBackUp Rel s' (l ++ es) (h ++ [.below b]) now) ∧
      ∀ u, a = .Up u → ∀ why, RfcFormIpReading.ipBackUp why u →
        ∃ s'' es', m.refused s' now why = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
     (a = .Done ∧ (OwesPrepare m s now ∨ HeldBack m s now) ∧
      ∃ es, r.controlOnly (l ++ es) (RfcFormIpReading.ipReading.below (downs h) (.record b)) ∧
        Rel s' (l ++ es) (h ++ [.offered b]) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)))

private theorem ipNativeCapEvolvedAt_reconfig6_arrives
    {c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st now b}
    (atSt : IpNativeCapEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (s1 : StackDriven.IpState R MB) (q1 : Whole.State)
    (hinv1 : IpNativeCapInv c e4 e6 r4 r6 st.groups4 st.groups6 s1 q1)
    (hnow1 : s1.host.now = s.host.now) (haged1 : q1.aged = st.q.aged) (hreasm1 : q1.reasm = st.q.reasm)
    (six1 : Configured6) (haddr : six1.addresses = s1.host.six.addresses) (hlen : six1.len = s1.host.six.len)
    (hMtuOk : installedAssigned6 s1 six1 ≠ [] → 1280 ≤ c.mtu.val)
    (v : Whole.Six) (hconf : v.configured = configuredOf six1)
    (hvgw : v.gateway = routerOf six1.gateway) (hvrt : v.router = routerOf six1.router)
    (evW : Whole.Ev)
    (made : v = sixAfterReport st.q.six evW)
    (hlim1 : tableLimits s1.host = tableLimits s.host)
    (hCase : (∃ lp, evW = .linkMtu lp ∧
        q1 = { st.q with linkMtu6 := linkMtuAfter (st.hostConfig c₀).mtu6 st.q.linkMtu6 lp }) ∨
      (∃ ar, evW = .linkAddress ar ∧ q1 = st.q))
    (hB : ipEvolvedBelow c₀ (.configuredReconfig6 evW (installedAssigned6 s1 six1) (gatewayOf six1)
        (core.cmp.impls.OrdU64.max (callNow now) s1.host.now)
        { v with held := v.assigned.take (stackV6Cap s1) }) =
      tookBelow RfcFormIpReading.ipReading h (.below b :: Machines.Calls.answer .Done : List IpEv))
    (s2 : StackDriven.IpState R MB)
    (post : Apply6StaticTruncPost { s1 with host := { s1.host with six := six1 } } (callNow now) r6 q1.owed s2)
    (differs : ∀ s3, (ipTakes R MB).arrive s now b = ok (.Done, s3) → s3.host = s2.host → v ≠ st.q.six)
    (run : ∀ s3, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
        (ipMem R MB) s2 = ok s3 →
      (ipTakes R MB).arrive s now b = ok (.Done, s3)) :
    IpNativeCapEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now b := by
  have hnow2 : s2.host.now = s.host.now := by rw [post.shape]; exact hnow1
  have hinv2 := ipNativeCapInv_reconfig_static hinv1 six1 haddr hlen hMtuOk v hconf hvgw hvrt (callNow now) post
  rw [post.recheck_view (c₀ := c₀) (st := st)
    ((congrArg Config.any_ip hinv1.shadowInv.cfgEq).trans (congrArg Config.any_ip atSt.cfgBase))
    atSt.routes6Eq.symm (by rw [hnow1]; exact atSt.aged.symm)] at hinv2
  obtain ⟨s3, hlower, hhost, hinv3⟩ := hinv2.lower_progress
  have hnow3 : s3.host.now = s.host.now := by rw [hhost]; exact hnow2
  let e6' := installedAssigned6 s1 six1
  let gw6' := gatewayOf six1
  let now6 := core.cmp.impls.OrdU64.max (callNow now) s1.host.now
  let six' : Whole.Six := { v with held := v.assigned.take (stackV6Cap s1) }
  let ev : IpEvolvedEv := .configuredReconfig6 evW e6' gw6' now6 six'
  let st' : IpEvolvedState :=
    { st with
      q :=
        { q1 with
          six := six'
          paths := strip6 q1.paths
          owed := q1.owed.filterMap ((st.reconfigView c₀ e6' gw6').recheck .V6 now6) } }
  have hReport : SixAfterReport st.places6 st.q.six evW six' :=
    (atSt.places.kept hlim1).reported (ipNativeEvolvedRuns_places6 atSt.runs) rfl made
      (differs s3 (run s3 hlower) hhost)
  have hHeld' : six'.held = e6'.map (fun e => (natBytes 16 e.address.val, e.«prefix».val)) := by
    show v.assigned.take (stackV6Cap s1) = e6'.map cidr6Of
    rw [assigned_configuredOf six1 v hconf, ← List.map_take]; rfl
  have hDefR' : six'.defaultRouter = routerOf gw6' := by
    unfold Whole.Six.defaultRouter gw6' gatewayOf
    rw [hvgw, hvrt]
    by_cases h0 : six1.gateway = 0#u128 <;> simp [routerOf, h0]
  have hStep : IpEvolvedStep c₀ st ev st' := by
    refine ⟨hReport, hHeld', hDefR', ?_⟩
    rcases hCase with ⟨lp, rfl, hq1⟩ | ⟨ar, rfl, hq1⟩
    · left; refine ⟨lp, rfl, ?_⟩; dsimp only [st']; rw [hq1]; rfl
    · right; refine ⟨ar, rfl, ?_⟩; dsimp only [st']; rw [hq1]; rfl
  have hRuns' : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ [ev]) st' :=
    .snoc atSt.runs hStep
  have hRunInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st' :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRuns'
  have hCfgBase' : { c with gateway6 := gw6' } = { st'.settings c₀ with gateway4 := st'.gateway4, gateway6 := gw6' } := by
    show { c with gateway6 := gw6' } = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := gw6' }
    rw [atSt.cfgBase]
  have hMtu' : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hKept' : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ [ev])
      (h ++ .below b :: Machines.Calls.answer .Done) := by
    refine kept_native_evolved_append hRunInit' atSt.kept ?_ ?_ ?_ ?_
    · simpa [List.flatMap_singleton] using hB
    · simp [ipEvolvedAbove, ev, tookAbove, Machines.Calls.answer]
    · simp [ipEvolvedUp, ev, ups, Machines.Calls.answer]
    · simp [ipEvolvedDown, ev, downs, Machines.Calls.answer]
  have hAt : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) [ev] := by
    intro x hx _ ht'; simp only [List.mem_singleton] at hx; subst hx; cases ht'
  refine ⟨.Done, s3, run s3 hlower, trivial, Or.inl ⟨[ev], fun _ => ⟨_, e4, e6', r4, r6, st', {
    cfgBase := hCfgBase', addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq, places := atSt.places.kept (by rw [hhost, post.shape]; exact hlim1)
    runs := hRuns', inv := hinv3
    v6_entries := by show ReasmV6Inv _ q1.reasm; rw [hreasm1]; exact atSt.v6_entries
    kept := hKept'
    now_eq := by rw [hnow3, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero]
    aged := by show q1.aged = s3.host.now.val; rw [haged1, hnow3]; exact atSt.aged }⟩,
    hAt, ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r hm _ => atSt.inv.shadowInv.sound k r hm) hRunInit'
      hinv3.shadowInv.heldNone (fun f hf => by rw [← hMtu']; exact hinv3.shadowInv.owedWire f hf) hAt,
    ⟨(fun h => by cases h), (fun _ h => by cases h)⟩⟩⟩

/-- **Link parameters (`ToIp.Parameters p_`) with ZERO `SixFitBounds`**:
unconditional when the router stays unchanged OR when no configured IPv6
address is currently assigned; needs only `1280 ≤ c₀.mtu.val` when a router
change installs a nonempty held prefix. -/
theorem ipNativeCapEvolvedRel_notice_parameters
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (now : U64) (p_ : fictionet_interface_packets.LinkParameters)
    (hMtu : s.host.six.router ≠ p_.router → installedAssigned6 s s.host.six ≠ [] → 1280 ≤ c₀.mtu.val)
    (rel : IpNativeCapEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpNativeCapEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Parameters p_) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  let mem := ipMem R MB
  obtain ⟨host, hlp_run, hnow1, hsix1, hlim1, hcfg1, hStep, hinv1⟩ :=
    ipNativeCapInv_link_parameters atSt.inv p_
  let seen := RfcFormIpReading.ipLinkParametersOf p_
  let q' := { st.q with linkMtu6 := linkMtuAfter c.mtu.val st.q.linkMtu6 seen }
  have hMtuBase : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  by_cases hsame : host.six.router = p_.router
  · have hr6 : Ip.router6 mem { s with host := host } (callNow now) p_.router = ok { s with host := host } := by
      unfold Ip.router6; simp [hsame]
    obtain ⟨s', hlower, hhost, hinv'⟩ := hinv1.lower_progress
    have hnow' : s'.host.now = s.host.now := by rw [hhost]; exact hnow1
    have hrouter : seen.router = st.q.six.router := by
      rw [hinv1.six.router]
      show (if p_.router = 0#u128 then none else some (natBytes 16 p_.router.val)) = routerOf host.six.router
      rw [hsame]; rfl
    have hStepH : Whole.HostStep (st.hosts c₀) ipChoices st.q (.linkMtu seen) q' :=
      Or.inl ⟨hrouter, by
        dsimp only [q']
        rw [show (st.hosts c₀).now st.q = hostOf c e4 e6 st.groups4 st.groups6 from atSt.hostConfig_eq, hostOf_mtu6]⟩
    have hRuns' : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
        (l ++ [.normal (.linkMtu seen)]) { st with q := q' } := .snoc atSt.runs ⟨⟨id, q', hStepH, rfl⟩, rfl⟩
    have hRunInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal (.linkMtu seen)]) { st with q := q' } :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRuns'
    have hKept' : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
        (l ++ [.normal (.linkMtu seen)]) (h ++ .below (.Parameters p_) :: Machines.Calls.answer .Done) :=
      kept_native_evolved_append hRunInit' atSt.kept
        (by simp [ipEvolvedBelow, tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, seen])
        (by simp [ipEvolvedAbove, tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [ipEvolvedUp, ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [ipEvolvedDown, downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
    have hAt : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now)
        [.normal (.linkMtu seen)] := by
      intro x hx _ ht'; simp only [List.mem_singleton] at hx; subst hx; cases ht'
    have harr : (ipTakes R MB).arrive s now (.Parameters p_) = ok (.Done, s') := by
      dsimp only [ipTakes]
      unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      rw [call_time_eq, bind_ok]
      change (do let h0 ← Host.link_parameters mem s.host p_
                 let s1 ← Ip.router6 mem { s with host := h0 } (callNow now) p_.router
                 let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
                 ok (fictionet_core.layer.Arrival.Done, s2)) = _
      dsimp only [mem]; rw [hlp_run, bind_tc_ok, hr6, bind_tc_ok, hlower, bind_tc_ok]
    refine ⟨.Done, s', harr, trivial, Or.inl ⟨[.normal (.linkMtu seen)],
      fun _ => ⟨c, e4, e6, r4, r6, { st with q := q' }, { atSt with
        runs := hRuns', inv := hinv', kept := hKept', places := atSt.places.kept (by keeps_places)
        now_eq := by rw [hnow', IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero]
        aged := by show st.q.aged = s'.host.now.val; rw [hnow']; exact atSt.aged }⟩,
      hAt, ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r hm _ => atSt.inv.shadowInv.sound k r hm) hRunInit'
        hinv'.shadowInv.heldNone (fun f hf => by rw [← hMtuBase]; exact hinv'.shadowInv.owedWire f hf) hAt,
      ⟨(fun h => by cases h), (fun _ h => by cases h)⟩⟩⟩
  · have hne : s.host.six.router ≠ p_.router := by rw [← hsix1]; exact hsame
    let six1 : Configured6 := { host.six with router := p_.router }
    have hInstSame : installedAssigned6 { s with host := host } six1 = installedAssigned6 s s.host.six := by
      unfold installedAssigned6 stackV6Cap
      rw [hlim1]
      have hAssEq : assignedFrom six1 0 = assignedFrom s.host.six 0 := by
        unfold assignedFrom holdFrom placesOf; simp only [six1, hsix1]
      rw [hAssEq]
    obtain ⟨s2, post⟩ := apply6_static_trunc_spec
      { s with host := { host with six := six1 } } (callNow now) r6
      hinv1.shadowInv.memLaws hinv1.sixLen hinv1.sixValid hinv1.shadowInv.routes6Take
      q'.owed hinv1.shadowInv.owed hinv1.shadowInv.icmpCountHalf
    have hr6 : Ip.router6 mem { s with host := host } (callNow now) p_.router = ok s2 := by
      unfold Ip.router6; have hb : (host.six.router != p_.router) = true := by simpa using hsame
      simp only [hb, ↓reduceIte]; exact post.run
    refine ipNativeCapEvolvedAt_reconfig6_arrives atSt { s with host := host } q' hinv1 hnow1 rfl rfl
      six1 rfl rfl (fun hNonEmpty => by rw [hMtuBase]; exact hMtu hne (by rw [← hInstSame]; exact hNonEmpty))
      { st.q.six with router := seen.router } hinv1.six.configured hinv1.six.gateway rfl (.linkMtu seen)
      rfl (host_link_parameters_keeps_six_fit hlp_run).2.1
      (Or.inl ⟨seen, rfl, by dsimp only [q']; rw [atSt.hostConfig_eq, hostOf_mtu6]⟩)
      (by simp [ipEvolvedBelow, tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, seen])
      s2 post (fun _ _ _ => router_differs hinv1.six.router hsame) (fun s3 hl => ?_)
    dsimp only [ipTakes]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
    change (do let h0 ← Host.link_parameters mem s.host p_
               let s1 ← Ip.router6 mem { s with host := h0 } (callNow now) p_.router
               let s2' ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
               ok (fictionet_core.layer.Arrival.Done, s2')) = _
    dsimp only [mem]; rw [hlp_run, bind_tc_ok, hr6, bind_tc_ok, hl, bind_tc_ok]

private theorem ipNativeCapEvolvedAt_address_unchanged
    {c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st}
    (now : U64) (r_ : fictionet_interface_packets.AddressReport)
    (atSt : IpNativeCapEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hAddr6 : Ip.address6 (ipMem R MB) s (callNow now) r_ = ok s)
    (hConf : (st.q.six.report (RfcFormIpReading.ipAddressReportOf r_)).configured = st.q.six.configured) :
    IpNativeCapEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Address r_) := by
  let mem := ipMem R MB
  obtain ⟨s', hlower, hhost, hinv'⟩ := atSt.inv.lower_progress
  have hnow' : s'.host.now = s.host.now := by rw [hhost]
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  let rep := RfcFormIpReading.ipAddressReportOf r_
  have hStepH : Whole.HostStep (st.hosts c₀) ipChoices st.q (.linkAddress rep) st.q := Or.inl ⟨hConf, rfl⟩
  have hRuns' : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
      (l ++ [.normal (.linkAddress rep)]) st := .snoc atSt.runs ⟨⟨id, st.q, hStepH, rfl⟩, rfl⟩
  have hRunInit' : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal (.linkAddress rep)]) st :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRuns'
  have hKept' : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      (l ++ [.normal (.linkAddress rep)]) (h ++ .below (.Address r_) :: Machines.Calls.answer .Done) :=
    kept_native_evolved_append hRunInit' atSt.kept
      (by simp [ipEvolvedBelow, tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, rep])
      (by simp [ipEvolvedAbove, tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [ipEvolvedUp, ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [ipEvolvedDown, downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
  have hAt : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now)
      [.normal (.linkAddress rep)] := by
    intro x hx _ ht'; simp only [List.mem_singleton] at hx; subst hx; cases ht'
  have harr : (ipTakes R MB).arrive s now (.Address r_) = ok (.Done, s') := by
    dsimp only [ipTakes]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
    change (do let s1 ← Ip.address6 mem s (callNow now) r_
               let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
               ok (fictionet_core.layer.Arrival.Done, s2)) = _
    dsimp only [mem]; rw [hAddr6, bind_tc_ok, hlower, bind_tc_ok]
  refine ⟨.Done, s', harr, trivial, Or.inl ⟨[.normal (.linkAddress rep)],
    fun _ => ⟨c, e4, e6, r4, r6, st, { atSt with
      runs := hRuns', inv := hinv', kept := hKept', places := atSt.places.kept (by keeps_places)
      now_eq := by rw [hnow', IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero]
      aged := by rw [hnow']; exact atSt.aged }⟩,
    hAt, ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r hm _ => atSt.inv.shadowInv.sound k r hm) hRunInit'
      hinv'.shadowInv.heldNone (fun f hf => by rw [← hMtu]; exact hinv'.shadowInv.owedWire f hf) hAt,
    ⟨(fun h => by cases h), (fun _ h => by cases h)⟩⟩⟩

private theorem ipNativeCapEvolvedAt_address_changed
    {c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st}
    (now : U64) (r_ : fictionet_interface_packets.AddressReport)
    (atSt : IpNativeCapEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (h1280 : 1280 ≤ c₀.mtu.val) (six1 : Configured6)
    (haddr : six1.addresses = s.host.six.addresses) (hlen : six1.len = s.host.six.len)
    (hgw : six1.gateway = s.host.six.gateway) (hrt : six1.router = s.host.six.router)
    (hConf : (st.q.six.report (RfcFormIpReading.ipAddressReportOf r_)).configured = configuredOf six1)
    (moved : six1.assigned ≠ s.host.six.assigned ∨ six1.deprecated ≠ s.host.six.deprecated)
    (hRun : ∀ s2, Ip.apply6 (ipMem R MB) { s with host := { s.host with six := six1 } } (callNow now) = ok s2 →
      Ip.address6 (ipMem R MB) s (callNow now) r_ = ok s2) :
    IpNativeCapEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Address r_) := by
  let mem := ipMem R MB
  have hMtuBase : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  obtain ⟨s2, post⟩ := apply6_static_trunc_spec { s with host := { s.host with six := six1 } } (callNow now) r6
    atSt.inv.shadowInv.memLaws (by rw [hlen]; exact atSt.inv.sixLen)
    (by show ∀ e ∈ six1.addresses.val.take six1.len.val, _; rw [haddr, hlen]; exact atSt.inv.sixValid)
    atSt.inv.shadowInv.routes6Take
    st.q.owed atSt.inv.shadowInv.owed atSt.inv.shadowInv.icmpCountHalf
  have h6 := hRun s2 post.run
  let rep := RfcFormIpReading.ipAddressReportOf r_
  refine ipNativeCapEvolvedAt_reconfig6_arrives atSt s st.q atSt.inv rfl rfl rfl six1 haddr hlen
    (fun _ => by rw [hMtuBase]; exact h1280)
    (st.q.six.report rep) hConf
    (by rw [hgw]; unfold Whole.Six.report; cases rep <;> exact atSt.inv.six.gateway)
    (by rw [hrt]; unfold Whole.Six.report; cases rep <;> exact atSt.inv.six.router)
    (.linkAddress rep) rfl rfl (Or.inr ⟨rep, rfl, rfl⟩)
    (by simp [ipEvolvedBelow, tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, rep])
    s2 post
    (fun s3 ran kept => report_differs atSt.inv.sixLen atSt.inv.six.configured ran fun same => by
      rw [kept, post.shape] at same
      exact moved.elim (absurd (congrArg Configured6.assigned same) ·)
        (absurd (congrArg Configured6.deprecated same) ·))
    (fun s3 hl => ?_)
  dsimp only [ipTakes]
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
  rw [call_time_eq, bind_ok]
  change (do let s1 ← Ip.address6 mem s (callNow now) r_
             let s2' ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
             ok (fictionet_core.layer.Arrival.Done, s2')) = _
  dsimp only [mem]; rw [h6, bind_tc_ok, hl, bind_tc_ok]

/-- **IPv6 address report (`ToIp.Address r_`, all 5 constructors) with ZERO
`SixFitBounds`**: requires only `1280 ≤ c₀.mtu.val` (delivered by the reached
link state via `linkSixNoticeMtuOk`), handling both fitting and truncated
capacity outcomes in preferred-then-deprecated configured order. -/
theorem ipNativeCapEvolvedRel_notice_address
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (now : U64) (r_ : fictionet_interface_packets.AddressReport)
    (h1280 : 1280 ≤ c₀.mtu.val)
    (rel : IpNativeCapEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpNativeCapEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Address r_) := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  cases r_ with
  | Deprecated a =>
    obtain ⟨asg, ch, hloop⟩ := deprecate6_loop_ok a true _ s.host.six false 0#usize atSt.inv.sixLen rfl
    cases ch with
    | true =>
      obtain ⟨hm, hch⟩ := deprecate6_loop_marks a true _ s.host.six false 0#usize atSt.inv.sixLen rfl _ _ _ _ _ _ _ _ hloop
      exact ipNativeCapEvolvedAt_address_changed now (.Deprecated a) atSt h1280
        { s.host.six with deprecated := asg } rfl rfl rfl rfl
        (by show (st.q.six.configured.map _) = _; rw [atSt.inv.six.configured, configuredOf_deprecated atSt.inv.sixLen hm])
        (Or.inr fun same => by
          obtain ⟨j, low, hj, ha, hb⟩ := (hch rfl).resolve_left (by decide)
          exact hb ((congrArg (fun marks => marks.val[j]?) same).symm.trans ((hm j).trans (ite_eq_left ⟨low, hj, ha⟩))))
        (fun s2 h2 => by unfold Ip.address6 Ip.deprecate6; simp only [hloop, bind_ok]; exact h2)
    | false =>
      obtain ⟨-, hasg, hmarks⟩ := deprecate6_loop_unchanged a true _ s.host.six false 0#usize atSt.inv.sixLen rfl _ _ _ _ _ _ _ hloop
      subst hasg
      exact ipNativeCapEvolvedAt_address_unchanged now (.Deprecated a) atSt
        (by unfold Ip.address6 Ip.deprecate6; simp only [hloop, bind_ok]; rfl)
        (by show (st.q.six.configured.map _) = _; rw [atSt.inv.six.configured]; exact configuredOf_deprecate_same atSt.inv.sixLen (fun j hj ha => hmarks j hj (Nat.zero_le _) ha))
  | Preferred a =>
    obtain ⟨asg, ch, hloop⟩ := deprecate6_loop_ok a false _ s.host.six false 0#usize atSt.inv.sixLen rfl
    cases ch with
    | true =>
      obtain ⟨hm, hch⟩ := deprecate6_loop_marks a false _ s.host.six false 0#usize atSt.inv.sixLen rfl _ _ _ _ _ _ _ _ hloop
      exact ipNativeCapEvolvedAt_address_changed now (.Preferred a) atSt h1280
        { s.host.six with deprecated := asg } rfl rfl rfl rfl
        (by show (st.q.six.configured.map _) = _; rw [atSt.inv.six.configured, configuredOf_deprecated atSt.inv.sixLen hm])
        (Or.inr fun same => by
          obtain ⟨j, low, hj, ha, hb⟩ := (hch rfl).resolve_left (by decide)
          exact hb ((congrArg (fun marks => marks.val[j]?) same).symm.trans ((hm j).trans (ite_eq_left ⟨low, hj, ha⟩))))
        (fun s2 h2 => by unfold Ip.address6 Ip.deprecate6; simp only [hloop, bind_ok]; exact h2)
    | false =>
      obtain ⟨-, hasg, hmarks⟩ := deprecate6_loop_unchanged a false _ s.host.six false 0#usize atSt.inv.sixLen rfl _ _ _ _ _ _ _ hloop
      subst hasg
      exact ipNativeCapEvolvedAt_address_unchanged now (.Preferred a) atSt
        (by unfold Ip.address6 Ip.deprecate6; simp only [hloop, bind_ok]; rfl)
        (by show (st.q.six.configured.map _) = _; rw [atSt.inv.six.configured]; exact configuredOf_deprecate_same atSt.inv.sixLen (fun j hj ha => hmarks j hj (Nat.zero_le _) ha))
  | Assigned a =>
    obtain ⟨asg, ch, hloop⟩ := address6_loop0_ok a _ s.host.six false 0#usize atSt.inv.sixLen rfl
    cases ch with
    | true =>
      obtain ⟨hm, hch⟩ := address6_loop0_marks a _ s.host.six false 0#usize atSt.inv.sixLen rfl _ _ _ _ _ _ _ _ hloop
      exact ipNativeCapEvolvedAt_address_changed now (.Assigned a) atSt h1280
        { s.host.six with assigned := asg } rfl rfl rfl rfl
        (by show (st.q.six.configured.map _) = _; rw [atSt.inv.six.configured, configuredOf_marked atSt.inv.sixLen hm])
        (Or.inl fun same => by
          obtain ⟨j, low, hj, ha, hb⟩ := (hch rfl).resolve_left (by decide)
          exact hb ((congrArg (fun marks => marks.val[j]?) same).symm.trans ((hm j).trans (ite_eq_left ⟨low, hj, ha⟩))))
        (fun s2 h2 => by unfold Ip.address6; simp only [hloop, bind_ok]; exact h2)
    | false =>
      obtain ⟨-, hasg, hmarks⟩ := address6_loop0_unchanged a _ s.host.six false 0#usize atSt.inv.sixLen rfl _ _ _ _ _ _ _ hloop
      subst hasg
      exact ipNativeCapEvolvedAt_address_unchanged now (.Assigned a) atSt
        (by unfold Ip.address6; simp only [hloop, bind_ok]; rfl)
        (by show (st.q.six.configured.map _) = _; rw [atSt.inv.six.configured]; exact configuredOf_mark_same atSt.inv.sixLen (fun j hj ha => hmarks j hj (Nat.zero_le _) ha))
  | Duplicate a d =>
    obtain ⟨asg, ch, hloop⟩ := address6_loop1_ok a _ s.host.six false 0#usize atSt.inv.sixLen rfl
    cases ch with
    | true =>
      obtain ⟨hm, hch⟩ := address6_loop1_marks a _ s.host.six false 0#usize atSt.inv.sixLen rfl _ _ _ _ _ _ _ _ hloop
      exact ipNativeCapEvolvedAt_address_changed now (.Duplicate a d) atSt h1280
        { s.host.six with assigned := asg } rfl rfl rfl rfl
        (by show (st.q.six.configured.map _) = _; rw [atSt.inv.six.configured, configuredOf_marked atSt.inv.sixLen hm])
        (Or.inl fun same => by
          obtain ⟨j, low, hj, ha, hb⟩ := (hch rfl).resolve_left (by decide)
          exact hb ((congrArg (fun marks => marks.val[j]?) same).symm.trans ((hm j).trans (ite_eq_left ⟨low, hj, ha⟩))))
        (fun s2 h2 => by unfold Ip.address6; simp only [hloop, bind_ok]; exact h2)
    | false =>
      obtain ⟨-, hasg, hmarks⟩ := address6_loop1_unchanged a _ s.host.six false 0#usize atSt.inv.sixLen rfl _ _ _ _ _ _ _ hloop
      subst hasg
      exact ipNativeCapEvolvedAt_address_unchanged now (.Duplicate a d) atSt
        (by unfold Ip.address6; simp only [hloop, bind_ok]; rfl)
        (by show (st.q.six.configured.map _) = _; rw [atSt.inv.six.configured]; exact configuredOf_mark_same atSt.inv.sixLen (fun j hj ha => hmarks j hj (Nat.zero_le _) ha))
  | Invalid a =>
    obtain ⟨asg, ch, hloop⟩ := address6_loop2_ok a _ s.host.six false 0#usize atSt.inv.sixLen rfl
    cases ch with
    | true =>
      obtain ⟨hm, hch⟩ := address6_loop2_marks a _ s.host.six false 0#usize atSt.inv.sixLen rfl _ _ _ _ _ _ _ _ hloop
      exact ipNativeCapEvolvedAt_address_changed now (.Invalid a) atSt h1280
        { s.host.six with assigned := asg } rfl rfl rfl rfl
        (by show (st.q.six.configured.map _) = _; rw [atSt.inv.six.configured, configuredOf_marked atSt.inv.sixLen hm])
        (Or.inl fun same => by
          obtain ⟨j, low, hj, ha, hb⟩ := (hch rfl).resolve_left (by decide)
          exact hb ((congrArg (fun marks => marks.val[j]?) same).symm.trans ((hm j).trans (ite_eq_left ⟨low, hj, ha⟩))))
        (fun s2 h2 => by unfold Ip.address6; simp only [hloop, bind_ok]; exact h2)
    | false =>
      obtain ⟨-, hasg, hmarks⟩ := address6_loop2_unchanged a _ s.host.six false 0#usize atSt.inv.sixLen rfl _ _ _ _ _ _ _ hloop
      subst hasg
      exact ipNativeCapEvolvedAt_address_unchanged now (.Invalid a) atSt
        (by unfold Ip.address6; simp only [hloop, bind_ok]; rfl)
        (by show (st.q.six.configured.map _) = _; rw [atSt.inv.six.configured]; exact configuredOf_mark_same atSt.inv.sixLen (fun j hj ha => hmarks j hj (Nat.zero_le _) ha))

end CapArrivalNotices


end StackGlue.Poll
