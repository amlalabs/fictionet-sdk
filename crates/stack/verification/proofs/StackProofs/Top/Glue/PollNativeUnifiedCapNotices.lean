import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory
import StackProofs.Top.Glue.PollEntryIpNativeCapInv
import StackProofs.Top.Glue.PollEntryIpReconfigRecheck

/-! IPv6 link notices on the unified native IP relation: what `Host.link_parameters`
and `Ip.apply6` change there, and the arrival clause of a notice that answers `Done`. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerSix IpLayerDropTo IpLayerReconfig
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

variable {im : IpMemory}

theorem noStaleRoute4_strip6 {r4 : List routes.Route4}
    {redir : Option (U32 × U32 × U8 × U32)} {paths : HostPaths}
    (fresh : r4 = [] ∨ NoStaleRoute4 redir paths) :
    r4 = [] ∨ NoStaleRoute4 redir (strip6 paths) :=
  fresh.imp_right fun old entry member => old entry (List.mem_filter.mp member).1

theorem routes6Clean_strip6 (r6 : List routes.Route6) (paths : HostPaths) :
    IpNativeStaticRoutes6Clean r6 (strip6 paths) :=
  fun _ _ member => by simpa using (List.mem_filter.mp member).2

/-- Quiet-tail arrival clause of a notice that answers `Done` and adds quiet events. -/
theorem IpNativeUnifiedAt.notice_done_quiet
    {c₀ c c' e4₀ e4 e4' e6 e6' r4 r4' r6 r6' g4 g6 six₀ ctor l₀ s s' l h st st' now b es}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom (IpEvQuiet apart) l₀ l) (hquiet : ∀ ev ∈ es, IpEvQuiet apart ev)
    (at_ : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At ((ipOwnClockRfc c₀ e4₀ g4 g6 six₀).clock l now) es)
    (run : (ipTakes im).arrive s now b = ok (.Done, s'))
    (next : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c' e4' e6' r4' r6' s'
      (l ++ es) (h ++ .below b :: Machines.Calls.answer .Done) st') :
    IpNativeUnifiedArrivesQuiet apart c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now b :=
  ⟨.Done, s', run, trivial, .inl ⟨es, fun _ => ⟨⟨_, _, _, _, _, _, next⟩, htail.append hquiet⟩, ipOwnClock_at at_,
    atSt.onTime next at_, nofun, nofun⟩⟩

/-- Quiet-tail arrival clause of a notice that answers `Done` and adds one quiet untimed event. -/
theorem IpNativeUnifiedAt.notice_arrives_quiet
    {c₀ c c' e4₀ e4 e4' e6 e6' r4 r4' r6 r6' g4 g6 six₀ ctor l₀ s s' l h st st' now b ev}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom (IpEvQuiet apart) l₀ l) (hquiet : IpEvQuiet apart ev)
    (untimed : ipNativeRoutedTime c₀ ev = none)
    (run : (ipTakes im).arrive s now b = ok (.Done, s'))
    (next : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c' e4' e6' r4' r6' s'
      (l ++ [ev]) (h ++ .below b :: Machines.Calls.answer .Done) st') :
    IpNativeUnifiedArrivesQuiet apart c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now b :=
  atSt.notice_done_quiet htail (List.forall_mem_singleton.mpr hquiet)
    (List.forall_mem_singleton.mpr fun _ timed => by cases untimed.symm.trans timed) run next

/-- The arrival clause of a notice that answers `Done` and adds one event without a time. -/
theorem IpNativeUnifiedAt.notice_arrives
    {c₀ c c' e4₀ e4 e4' e6 e6' r4 r4' r6 r6' g4 g6 six₀ ctor s s' l h st st' now b ev}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (untimed : ipNativeRoutedTime c₀ ev = none)
    (run : (ipTakes im).arrive s now b = ok (.Done, s'))
    (next : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c' e4' e6' r4' r6' s'
      (l ++ [ev]) (h ++ .below b :: Machines.Calls.answer .Done) st') :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now b := by
  have hAt : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At
      ((ipOwnClockRfc c₀ e4₀ g4 g6 six₀).clock l now) [ev] := by
    intro x hx t ht
    rw [List.mem_singleton.mp hx] at ht
    cases untimed.symm.trans ht
  exact ⟨.Done, s', run, trivial, Or.inl ⟨[ev], fun _ => ⟨_, _, _, _, _, _, next⟩, ipOwnClock_at hAt,
    atSt.onTime next hAt,
    (fun held => by cases held), (fun _ up => by cases up)⟩⟩

/-- Quiet-tail notice that changes Six: adds one `configuredReconfig6` event (which is `IpEvQuiet`). -/
theorem IpNativeUnifiedAt.reconfig6_arrives_quiet
    {c₀ e4₀ g4 g6 six₀ ctor l₀ c e4 e6 r4 r6 s l h st now b}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom (IpEvQuiet apart) l₀ l)
    (s1 : StackDriven.IpState im) (q1 : Whole.State)
    (inv1 : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s1 q1)
    (hnow1 : s1.host.now = s.host.now) (hident1 : s1.host.ident4 = s.host.ident4) (haged1 : q1.aged = st.q.aged)
    (hreasm1 : q1.reasm = st.q.reasm)
    (hredir1 : redirOf s1.host = redirOf s.host) (hpaths1 : q1.paths = st.q.paths)
    (six1 : Configured6) (haddr : six1.addresses = s1.host.six.addresses) (hlen : six1.len = s1.host.six.len)
    (hMtuOk : installedAssigned6 s1 six1 ≠ [] → 1280 ≤ c.mtu.val)
    (v : Whole.Six) (hconf : v.configured = configuredOf six1)
    (hvgw : v.gateway = routerOf six1.gateway) (hvrt : v.router = routerOf six1.router)
    (evW : Whole.Ev)
    (made : v = sixAfterReport st.q.six evW)
    (settled : SameSettled s s1)
    (hCase : (∃ lp, evW = .linkMtu lp ∧
        q1 = { st.q with linkMtu6 := linkMtuAfter (st.hostConfig c₀).mtu6 st.q.linkMtu6 lp }) ∨
      (∃ ar, evW = .linkAddress ar ∧ q1 = st.q))
    (hB : ipNativeRoutedBelow c₀ (.evolved (.normal evW)) =
      tookBelow RfcFormIpReading.ipReading h (.below b :: Machines.Calls.answer .Done : List IpEv))
    (s2 : StackDriven.IpState im)
    (post : Apply6StaticTruncPost { s1 with host := { s1.host with six := six1 } } (callNow now) r6 q1.owed s2)
    (differs : v ≠ st.q.six)
    (run : ∀ s3, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
        (ipMem im) s2 = ok s3 →
      (ipTakes im).arrive s now b = ok (.Done, s3)) :
    IpNativeUnifiedArrivesQuiet apart c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now b := by
  have hnow2 : s2.host.now = s.host.now := by rw [post.shape]; exact hnow1
  obtain ⟨hRedir2, hAss2, inv2⟩ :=
    IpNativeEvolvedInv.reconfig_static inv1 six1 haddr hlen hMtuOk v hconf hvgw hvrt (callNow now) post
  rw [post.recheck_view (c₀ := c₀) (st := st)
    ((congrArg Config.any_ip inv1.cfgEq).trans (congrArg Config.any_ip atSt.cfgBase))
    atSt.routes6Eq.symm (by rw [hnow1]; exact atSt.aged.symm)] at inv2
  obtain ⟨s3, hlower, hhost, inv3⟩ := inv2.lower_progress
  have hnow3 : s3.host.now = s.host.now := by rw [hhost]; exact hnow2
  have hRedir3 : redirOf s3.host = redirOf s.host := by rw [hhost, hRedir2, hredir1]
  let e6' : Addresses6 := ⟨installedAssigned6 s1 six1, configuredCidrs six1, duplicateCidrs six1⟩
  let now6 := core.cmp.impls.OrdU64.max (callNow now) s1.host.now
  let six' : Whole.Six := { v with held := v.assigned.take (stackV6Cap s1) }
  let ev : IpNativeRoutedEv := .evolved (.configuredReconfig6 evW e6' (gatewayOf six1) now6 six')
  let st' : IpEvolvedState :=
    { st with
      q :=
        { q1 with
          six := six'
          paths := strip6 q1.paths
          owed := recheckAll ((st.reconfigView c₀ e6' (gatewayOf six1)).recheck .V6 now6) q1.owed } }
  have hReport : SixAfterReport st.places6 st.q.six evW six' :=
    (atSt.places.kept settled.limits).reported (ipNativeRoutedRuns_places6 atSt.runs.runs) rfl made differs
  have hHeld : six'.held = e6'.held.map (fun e => (natBytes 16 e.address.val, e.«prefix».val)) := inv3.six.held
  have hNetworks : six'.configured.map (·.cidr) = e6'.configured.map cidr6Of := by
    show v.configured.map (·.cidr) = _
    rw [hconf]; exact configuredOf_cidrs six1
  have hDuplicates (a : U128) : (six'.configured.any fun e => decide (e.cidr.1 = natBytes 16 a.val) && e.duplicate) =
      e6'.duplicates.any fun d => decide (d = a) := by
    show (v.configured.any _) = _
    rw [hconf]; exact configuredOf_duplicates six1 a
  have hDef : six'.defaultRouter = routerOf (gatewayOf six1) := by
    unfold Whole.Six.defaultRouter gatewayOf
    rw [hvgw, hvrt]
    by_cases h0 : six1.gateway = 0#u128 <;> simp [routerOf, h0]
  have hStep : IpNativeRoutedStep c₀ st ev st' := by
    refine ⟨⟨hReport, hHeld, ⟨hNetworks, hDuplicates⟩, hDef, ?_⟩, IpEvolvedEv.noEnd4
        (by rcases hCase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl)⟩
    rcases hCase with ⟨lp, rfl, hq1⟩ | ⟨ar, rfl, hq1⟩
    · left; refine ⟨lp, rfl, ?_⟩; dsimp only [st']; rw [hq1]; rfl
    · right; refine ⟨ar, rfl, ?_⟩; dsimp only [st']; rw [hq1]; rfl
  have hRuns := atSt.runs.snoc hStep (i' := IpLayerId4.hostIds s3.host)
    (IpLayerId4.hostIds_idle (by rw [hhost, post.shape]; exact hident1) (by rw [hnow3]))
  refine atSt.notice_arrives_quiet (ev := ev) htail (ipEvQuiet_of_configuredReconfig6 ..) rfl (run s3 hlower)
    (st' := st') (c' := { c with gateway6 := gatewayOf six1 }) { atSt with
      cfgBase := by
        show { c with gateway6 := gatewayOf six1 } = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := gatewayOf six1 }
        rw [atSt.cfgBase]
      places := atSt.places.kept (by rw [hhost, post.shape]; exact settled.limits)
      tables := by
        rw [(SameFitted.of_host hhost).settled.liveTables_eq, post.shape]
        exact settled.liveTables_eq.trans atSt.tables
      runs := hRuns
      inv := inv3
      noStale4 := by
        rw [hRedir3]; show r4 = [] ∨ NoStaleRoute4 (redirOf s.host) (strip6 q1.paths)
        rw [hpaths1]; exact noStaleRoute4_strip6 atSt.noStale4
      clean6 := routes6Clean_strip6 r6 q1.paths
      v6_entries := by show ReasmV6Inv _ q1.reasm; rw [hreasm1]; exact atSt.v6_entries
      kept := kept_native_routed_append hRuns atSt.kept
        ((List.flatMap_singleton ..).trans hB) rfl .nil .nil
      control := atSt.control.step hStep (by rcases hCase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl)
        (by rcases hCase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl)
      passed := atSt.passed.append (by simp [answer])
      redirects := atSt.redirects_after fun _ => hRedir3.symm.trans
      hops := atSt.hops_step hStep
      reports := atSt.reports.kept (arrive_held (run s3 hlower)).groups
      errors := atSt.errors_after (SameFitted.of (IpLayerTop.arrive_reads StackDriven.ipMem_laws (run s3 hlower))).limit4_eq
        (by rcases hCase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl)
      now_eq := by rw [hnow3, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero]
      aged := by show q1.aged = s3.host.now.val; rw [haged1, hnow3]; exact atSt.aged }

/-- A notice that changes Six: it runs `Ip.apply6` and then `lower_progress`, and
adds one `configuredReconfig6` event with the held addresses cut at the native capacity. -/
theorem IpNativeUnifiedAt.reconfig6_arrives
    {c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st now b}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (s1 : StackDriven.IpState im) (q1 : Whole.State)
    (inv1 : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s1 q1)
    (hnow1 : s1.host.now = s.host.now) (hident1 : s1.host.ident4 = s.host.ident4) (haged1 : q1.aged = st.q.aged)
    (hreasm1 : q1.reasm = st.q.reasm)
    (hredir1 : redirOf s1.host = redirOf s.host) (hpaths1 : q1.paths = st.q.paths)
    (six1 : Configured6) (haddr : six1.addresses = s1.host.six.addresses) (hlen : six1.len = s1.host.six.len)
    (hMtuOk : installedAssigned6 s1 six1 ≠ [] → 1280 ≤ c.mtu.val)
    (v : Whole.Six) (hconf : v.configured = configuredOf six1)
    (hvgw : v.gateway = routerOf six1.gateway) (hvrt : v.router = routerOf six1.router)
    (evW : Whole.Ev)
    (made : v = sixAfterReport st.q.six evW)
    (settled : SameSettled s s1)
    (hCase : (∃ lp, evW = .linkMtu lp ∧
        q1 = { st.q with linkMtu6 := linkMtuAfter (st.hostConfig c₀).mtu6 st.q.linkMtu6 lp }) ∨
      (∃ ar, evW = .linkAddress ar ∧ q1 = st.q))
    (hB : ipNativeRoutedBelow c₀ (.evolved (.normal evW)) =
      tookBelow RfcFormIpReading.ipReading h (.below b :: Machines.Calls.answer .Done : List IpEv))
    (s2 : StackDriven.IpState im)
    (post : Apply6StaticTruncPost { s1 with host := { s1.host with six := six1 } } (callNow now) r6 q1.owed s2)
    (differs : v ≠ st.q.six)
    (run : ∀ s3, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
        (ipMem im) s2 = ok s3 →
      (ipTakes im).arrive s now b = ok (.Done, s3)) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now b :=
  (atSt.reconfig6_arrives_quiet (apart := True) (l₀ := l) (.refl) s1 q1 inv1 hnow1 hident1 haged1 hreasm1 hredir1 hpaths1
    six1 haddr hlen hMtuOk v hconf hvgw hvrt evW made settled hCase hB s2 post differs run).imp (·.1)

end StackGlue.Poll
