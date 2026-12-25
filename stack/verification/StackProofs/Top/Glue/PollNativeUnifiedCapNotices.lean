import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory
import StackProofs.Top.Glue.PollEntryIpNativeCapInv
import StackProofs.Top.Glue.PollEntryIpReconfigRecheck

/-! IPv6 link notices on the unified native IP relation: what `Host.link_parameters`
and `Ip.apply6` change there, and the arrival clause of a notice that answers `Done`. -/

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

variable {R MB : Usize}

theorem noStaleRoute4_strip6 {r4 : List routes.Route4}
    {redir : Option (U32 × U32 × U8 × U32)} {paths : HostPaths}
    (fresh : r4 = [] ∨ NoStaleRoute4 redir paths) :
    r4 = [] ∨ NoStaleRoute4 redir (strip6 paths) :=
  fresh.imp_right fun old entry member => old entry (List.mem_filter.mp member).1

theorem routes6Clean_strip6 (r6 : List routes.Route6) (paths : HostPaths) :
    IpNativeStaticRoutes6Clean r6 (strip6 paths) :=
  fun _ _ member => by simpa using (List.mem_filter.mp member).2

/-- Native `Host.link_parameters` on the unified invariant: it changes the IPv6
link MTU and the IPv6 payload limit, and nothing else. -/
theorem IpNativeUnifiedInv.link_parameters {c e4 e6 r4 r6 g4 g6 s q}
    (inv : IpNativeUnifiedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
    (p : fictionet_interface_packets.LinkParameters) :
    ∃ host, Host.link_parameters (ipMem R MB) s.host p = ok host ∧
      host.now = s.host.now ∧ host.six = s.host.six ∧ redirOf host = redirOf s.host ∧
      tableLimits host = tableLimits s.host ∧
      IpNativeUnifiedInv c e4 e6 r4 r6 g4 g6 { s with host := host }
        { q with linkMtu6 := linkMtuAfter c.mtu.val q.linkMtu6 (RfcFormIpReading.ipLinkParametersOf p) } := by
  have cfgEq : s.host.config.mtu = c.mtu := inv.shadowRouted.mtuEq
  obtain ⟨lo, hi⟩ := nativeConfigOk_mtu4_ge_68 inv.shadowRouted.cfgOk
  obtain ⟨host, run, fields⟩ := host_link_parameters_spec_ge_68 (ipMem R MB) s.host p
    (by rw [cfgEq]; exact lo) (by rw [cfgEq]; exact hi)
  by_cases valid : 1280 ≤ p.link_mtu.val
  · obtain ⟨mtu, payload, shape⟩ := ite_eq_left valid ▸ fields
    obtain ⟨shHost, shRun, -, -, -, -, -, shInv⟩ :=
      ipNativeEvolvedInv_link_parameters inv.shadowRouted.toEvolvedCleared p
    obtain ⟨h1, run1, fields1⟩ := host_link_parameters_spec_ge_68 (ipMem R MB)
      { (withShadowSix s e6).host with redirect4_set := false, last4 := (0#u32, none) } p
      (by change 68 ≤ s.host.config.mtu.val; rw [cfgEq]; exact lo)
      (by change s.host.config.mtu.val ≤ 65535; rw [cfgEq]; exact hi)
    obtain rfl : h1 = shHost := Result.ok_injective (run1.symm.trans shRun)
    obtain ⟨mtu1, payload1, shape1⟩ := ite_eq_left valid ▸ fields1
    have sameMtu : h1.link_mtu6 = host.link_mtu6 := UScalar.eq_of_val_eq (mtu1.trans mtu.symm)
    have samePay : h1.payload_max.2 = host.payload_max.2 :=
      UScalar.eq_of_val_eq (by rw [payload1, payload, sameMtu])
    rw [sameMtu, samePay] at shape1
    have pmax := shInv.pmax
    rw [shape1] at pmax
    refine ⟨host, run, by rw [shape], by rw [shape], by rw [shape]; rfl, by rw [shape]; rfl, ?_⟩
    rw [shape]
    exact { inv with
      shadowRouted := { inv.shadowRouted with
        pmax := pmax.frame rfl rfl rfl
        routeCache := ⟨inv.shadowRouted.routeCache.last4_empty, inv.shadowRouted.routeCache.last6_valid⟩ } }
  · obtain rfl : host = s.host := by simpa only [ite_eq_right valid] using fields
    refine ⟨s.host, run, rfl, rfl, rfl, rfl, ?_⟩
    have unchanged : linkMtuAfter c.mtu.val q.linkMtu6 (RfcFormIpReading.ipLinkParametersOf p) =
        q.linkMtu6 := ite_eq_right valid
    rw [unchanged]; exact inv

/-- Native `Ip.apply6` on the unified invariant. The held addresses are the
assigned ones cut at the native capacity; IPv6 route cache entries go, and the
owed ICMPv6 frames are checked against the new addresses. The IPv4 Redirect and
the static routes stay. -/
theorem IpNativeUnifiedInv.reconfig_static {c e4 e6 r4 r6 g4 g6 s q}
    (inv : IpNativeUnifiedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
    (six1 : Configured6) (haddr : six1.addresses = s.host.six.addresses) (hlen : six1.len = s.host.six.len)
    (hMtuOk : installedAssigned6 s six1 ≠ [] → 1280 ≤ c.mtu.val)
    (v : Whole.Six) (hconf : v.configured = configuredOf six1)
    (hvgw : v.gateway = routerOf six1.gateway) (hvrt : v.router = routerOf six1.router)
    (now : U64) {s' : StackDriven.IpState R MB}
    (post : Apply6StaticTruncPost { s with host := { s.host with six := six1 } } now r6 q.owed s') :
    let e6' := installedAssigned6 s six1
    redirOf s'.host = redirOf s.host ∧ assignedFrom s'.host.six 0 = assignedFrom six1 0 ∧
    IpNativeUnifiedInv { c with gateway6 := gatewayOf six1 } e4 e6' r4 r6 g4 g6 s'
      { q with
        six := { v with held := v.assigned.take (stackV6Cap s) }
        paths := strip6 q.paths
        owed := q.owed.filterMap ((ipAdmissionView s'.host).recheck .V6
          (core.cmp.impls.OrdU64.max now s.host.now)) } := by
  intro e6'
  generalize hCheck : (ipAdmissionView s'.host).recheck .V6 (core.cmp.impls.OrdU64.max now s.host.now) = check
  have hKeeps : ∀ a f, check a = some f → f.bytes = a.bytes ∧ f.tos = a.tos := fun a f kept =>
    IpAdmissionView.recheck_six_keeps (hCheck ▸ kept)
  have howes : Owes (ipMem R MB) s'.host.icmp (q.owed.filterMap check) := hCheck ▸ post.owes
  clear hCheck
  obtain ⟨-, shape, addrs, hcount, hsize, -, -⟩ := post
  generalize hV : s'.host.v6 = V at shape addrs
  generalize hN : s'.host.v6_len = N at shape addrs
  generalize hI : s'.host.icmp = I at shape hcount hsize howes
  generalize hC : s'.host.six.changes = C at shape
  subst shape
  dsimp only at addrs hcount hsize howes ⊢
  have hInstEq : installedAssigned6 { s with host := { s.host with six := six1 } } six1 = e6' := rfl
  rw [hInstEq] at addrs
  have old := inv.shadowRouted
  have hCfgEq : s.host.config = c := old.cfgEq
  have hCfgOk' : RoutedConfigOk { c with gateway6 := gatewayOf six1 } e4 e6' g4 g6 :=
    { old.cfgOk with
      mtu_ge := by
        show (if e6' = [] then 68 else 1280) ≤ c.mtu.val
        split
        · exact (nativeConfigOk_mtu4_ge_68 old.cfgOk).1
        · rename_i hne; exact hMtuOk hne
      addrs6_ok := fun e he => by
        have hm := mem_installedAssigned6 he
        rw [haddr, hlen] at hm
        exact inv.sixValid e hm }
  have hOwedWire' : ∀ f ∈ q.owed.filterMap check, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧
    (byteAt f.bytes 0 / 16 = 4 → IpLayerSend.OwedHeader4 f.bytes) := by
    intro f hf
    obtain ⟨a, ha, hSurv⟩ := List.mem_filterMap.mp hf
    have hbt := hKeeps a f hSurv
    rw [hbt.1, hbt.2]; exact inv.shadowRouted.owedWire a ha
  have hLe8 : e6'.length ≤ 8 := (installedAssigned6_length_le_four s six1).trans (by decide)
  have hHeld : v.assigned.take (stackV6Cap s) = e6'.map cidr6Of := by
    rw [assigned_configuredOf six1 v hconf, ← List.map_take]; rfl
  obtain ⟨s6', hRef6, hLe6, -, hTake6⟩ := addrs
  refine ⟨rfl, rfl, ?_⟩
  exact
    { shadowRouted := { old with
        cfgEq := by
          show { s.host.config with gateway6 := gatewayOf six1 } = _
          rw [hCfgEq]
        cfgOk := hCfgOk'
        pmax := { old.pmax with }
        addr6 := ⟨s6', hRef6, hLe6, hTake6⟩
        routeCache := ⟨old.routeCache.last4_empty, fun _ _ _ h => by cases h⟩
        owed := howes
        icmpCountHalf := by
          show I.count.val + I.count.val ≤ Usize.max; rw [hcount]; exact old.icmpCountHalf
        icmpSizeMtu := by show c.mtu.val ≤ I.size.val; rw [hsize]; exact old.icmpSizeMtu
        icmpSizeMax := by show I.size.val ≤ 65535; rw [hsize]; exact old.icmpSizeMax
        owedWire := hOwedWire'
        paths := RoutedPaths.strip6 (c := c) (c' := { c with gateway6 := gatewayOf six1 }) rfl rfl old.paths
        ringFrozen := by show q.ring = I.count.val; rw [hcount]; exact old.ringFrozen
        sixLen := by show (shadowSixOf e6' _ _ _).len.val ≤ 8; rw [shadowSixOf_len hLe8]; exact hLe8
        six := .of_sixRel_held (shadowSixOf_sixRel hLe8 (gatewayOf_eq six1)) (installedAssigned6_length_le_cap s six1)
        sixValid := fun e he => by
          change e ∈ (shadowSixOf e6' six1.gateway six1.router C).addresses.val.take
            (shadowSixOf e6' six1.gateway six1.router C).len.val at he
          rw [shadowSixOf_addresses_take hLe8] at he
          exact hCfgOk'.addrs6_ok e he }
      sixLen := by rw [hlen]; exact inv.sixLen
      sixValid := by
        show ∀ e ∈ six1.addresses.val.take six1.len.val, _
        rw [haddr, hlen]; exact inv.sixValid
      six :=
        { configured := hconf, held := hHeld, held_assigned := rfl
          gateway := hvgw, router := hvrt, default := gatewayOf_eq six1 } }

/-- Quiet-tail arrival clause of a notice that answers `Done` and adds one quiet untimed event. -/
theorem IpNativeUnifiedAt.notice_arrives_quiet
    {c₀ c c' e4₀ e4 e4' e6 e6' r4 r4' r6 r6' g4 g6 six₀ ctor l₀ s s' l h st st' now b ev}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom IpEvQuiet l₀ l) (hquiet : IpEvQuiet ev)
    (untimed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).time ev = none)
    (run : (ipTakes R MB).arrive s now b = ok (.Done, s'))
    (next : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c' e4' e6' r4' r6' s'
      (l ++ [ev]) (h ++ .below b :: Machines.Calls.answer .Done) st') :
    IpNativeUnifiedArrivesQuiet c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now b := by
  have hAt : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At
      ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now) [ev] := by
    intro x hx t ht
    rw [List.mem_singleton.mp hx, untimed] at ht; cases ht
  exact ⟨.Done, s', run, trivial, Or.inl ⟨[ev],
    fun _ => ⟨⟨_, _, _, _, _, _, next⟩, htail.append fun x hx => by simp at hx; subst hx; exact hquiet⟩, hAt,
    ipNativeRouted_onTime_of_runs atSt.runsInit (fun k r hm _ => atSt.inv.shadowRouted.sound k r hm)
      next.runsInit next.inv.shadowRouted.heldNone
      (next.inv.shadowRouted.owedFits next.mtu_eq_base) hAt,
    (fun held => by cases held), (fun _ up => by cases up)⟩⟩

/-- The arrival clause of a notice that answers `Done` and adds one event without a time. -/
theorem IpNativeUnifiedAt.notice_arrives
    {c₀ c c' e4₀ e4 e4' e6 e6' r4 r4' r6 r6' g4 g6 six₀ ctor s s' l h st st' now b ev}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (untimed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).time ev = none)
    (run : (ipTakes R MB).arrive s now b = ok (.Done, s'))
    (next : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c' e4' e6' r4' r6' s'
      (l ++ [ev]) (h ++ .below b :: Machines.Calls.answer .Done) st') :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now b := by
  have hAt : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At
      ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now) [ev] := by
    intro x hx t ht
    rw [List.mem_singleton.mp hx, untimed] at ht; cases ht
  exact ⟨.Done, s', run, trivial, Or.inl ⟨[ev], fun _ => ⟨_, _, _, _, _, _, next⟩, hAt,
    ipNativeRouted_onTime_of_runs atSt.runsInit (fun k r hm _ => atSt.inv.shadowRouted.sound k r hm)
      next.runsInit next.inv.shadowRouted.heldNone
      (next.inv.shadowRouted.owedFits next.mtu_eq_base) hAt,
    (fun held => by cases held), (fun _ up => by cases up)⟩⟩

/-- Quiet-tail notice that changes Six: adds one `configuredReconfig6` event (which is `IpEvQuiet`). -/
theorem IpNativeUnifiedAt.reconfig6_arrives_quiet
    {c₀ e4₀ g4 g6 six₀ ctor l₀ c e4 e6 r4 r6 s l h st now b}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom IpEvQuiet l₀ l)
    (s1 : StackDriven.IpState R MB) (q1 : Whole.State)
    (inv1 : IpNativeUnifiedInv c e4 e6 r4 r6 st.groups4 st.groups6 s1 q1)
    (hnow1 : s1.host.now = s.host.now) (haged1 : q1.aged = st.q.aged) (hreasm1 : q1.reasm = st.q.reasm)
    (hredir1 : redirOf s1.host = redirOf s.host) (hpaths1 : q1.paths = st.q.paths)
    (six1 : Configured6) (haddr : six1.addresses = s1.host.six.addresses) (hlen : six1.len = s1.host.six.len)
    (hMtuOk : installedAssigned6 s1 six1 ≠ [] → 1280 ≤ c.mtu.val)
    (hLow : c₀.mtu.val < 1280 → assignedFrom six1 0 = [])
    (v : Whole.Six) (hconf : v.configured = configuredOf six1)
    (hvgw : v.gateway = routerOf six1.gateway) (hvrt : v.router = routerOf six1.router)
    (evW : Whole.Ev)
    (made : v = sixAfterReport st.q.six evW)
    (hlim1 : tableLimits s1.host = tableLimits s.host)
    (hCase : (∃ lp, evW = .linkMtu lp ∧
        q1 = { st.q with linkMtu6 := linkMtuAfter (st.hostConfig c₀).mtu6 st.q.linkMtu6 lp }) ∨
      (∃ ar, evW = .linkAddress ar ∧ q1 = st.q))
    (hB : ipNativeRoutedBelow c₀ (.evolved (.normal evW)) =
      tookBelow RfcFormIpReading.ipReading h (.below b :: Machines.Calls.answer .Done : List IpEv))
    (s2 : StackDriven.IpState R MB)
    (post : Apply6StaticTruncPost { s1 with host := { s1.host with six := six1 } } (callNow now) r6 q1.owed s2)
    (differs : ∀ s3, (ipTakes R MB).arrive s now b = ok (.Done, s3) → s3.host = s2.host → v ≠ st.q.six)
    (run : ∀ s3, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
        (ipMem R MB) s2 = ok s3 →
      (ipTakes R MB).arrive s now b = ok (.Done, s3)) :
    IpNativeUnifiedArrivesQuiet c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now b := by
  have hnow2 : s2.host.now = s.host.now := by rw [post.shape]; exact hnow1
  obtain ⟨hRedir2, hAss2, inv2⟩ :=
    inv1.reconfig_static six1 haddr hlen hMtuOk v hconf hvgw hvrt (callNow now) post
  rw [post.recheck_view (c₀ := c₀) (st := st)
    ((congrArg Config.any_ip inv1.shadowRouted.cfgEq).trans (congrArg Config.any_ip atSt.cfgBase))
    atSt.routes6Eq.symm (by rw [hnow1]; exact atSt.aged.symm)] at inv2
  obtain ⟨s3, hlower, hhost, inv3⟩ := inv2.lower_progress
  have hnow3 : s3.host.now = s.host.now := by rw [hhost]; exact hnow2
  have hRedir3 : redirOf s3.host = redirOf s.host := by rw [hhost, hRedir2, hredir1]
  let e6' := installedAssigned6 s1 six1
  let now6 := core.cmp.impls.OrdU64.max (callNow now) s1.host.now
  let six' : Whole.Six := { v with held := v.assigned.take (stackV6Cap s1) }
  let ev : IpNativeRoutedEv := .evolved (.configuredReconfig6 evW e6' (gatewayOf six1) now6 six')
  let st' : IpEvolvedState :=
    { st with
      q :=
        { q1 with
          six := six'
          paths := strip6 q1.paths
          owed := q1.owed.filterMap ((st.reconfigView c₀ e6' (gatewayOf six1)).recheck .V6 now6) } }
  have hReport : SixAfterReport st.places6 st.q.six evW six' :=
    (atSt.places.kept hlim1).reported (ipNativeRoutedRuns_places6 atSt.runs) rfl made
      (differs s3 (run s3 hlower) hhost)
  have hHeld : six'.held = e6'.map (fun e => (natBytes 16 e.address.val, e.«prefix».val)) := inv3.six.held
  have hDef : six'.defaultRouter = routerOf (gatewayOf six1) := by
    unfold Whole.Six.defaultRouter gatewayOf
    rw [hvgw, hvrt]
    by_cases h0 : six1.gateway = 0#u128 <;> simp [routerOf, h0]
  have hStep : IpNativeRoutedStep c₀ st ev st' := by
    refine ⟨⟨hReport, hHeld, hDef, ?_⟩, IpEvolvedEv.noEnd4 (by rcases hCase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl)⟩
    rcases hCase with ⟨lp, rfl, hq1⟩ | ⟨ar, rfl, hq1⟩
    · left; refine ⟨lp, rfl, ?_⟩; dsimp only [st']; rw [hq1]; rfl
    · right; refine ⟨ar, rfl, ?_⟩; dsimp only [st']; rw [hq1]; rfl
  have hRuns := atSt.runs.snoc hStep
  refine atSt.notice_arrives_quiet (ev := ev) htail (ipEvQuiet_of_configuredReconfig6 ..) rfl (run s3 hlower)
    (st' := st') (c' := { c with gateway6 := gatewayOf six1 }) { atSt with
      cfgBase := by
        show { c with gateway6 := gatewayOf six1 } = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := gatewayOf six1 }
        rw [atSt.cfgBase]
      places := atSt.places.kept (by rw [hhost, post.shape]; exact hlim1)
      runs := hRuns
      inv := inv3
      noStale4 := by
        rw [hRedir3]; show r4 = [] ∨ NoStaleRoute4 (redirOf s.host) (strip6 q1.paths)
        rw [hpaths1]; exact noStaleRoute4_strip6 atSt.noStale4
      clean6 := routes6Clean_strip6 r6 q1.paths
      lt1280NoV6 := fun low => by rw [hhost, hAss2]; exact hLow low
      v6_entries := by show ReasmV6Inv _ q1.reasm; rw [hreasm1]; exact atSt.v6_entries
      kept := kept_native_routed_append (runs_start_imp (fun _ hi =>
          ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRuns) atSt.kept
        ((List.flatMap_singleton ..).trans hB) rfl .nil .nil
      control := atSt.control.step hStep (by rcases hCase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl)
      left := atSt.left.append (by simp)
      noRedirect := atSt.noRedirect_after hRedir3.trans
      hops := atSt.hops_step hStep
      errors := atSt.errors_after (SameFitted.of (IpLayerTop.arrive_reads StackDriven.ipMem_laws (run s3 hlower))).limit4_eq
        (by rcases hCase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl)
      now_eq := by rw [hnow3, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero]
      aged := by show q1.aged = s3.host.now.val; rw [haged1, hnow3]; exact atSt.aged }

/-- A notice that changes Six: it runs `Ip.apply6` and then `lower_progress`, and
adds one `configuredReconfig6` event with the held addresses cut at the native capacity. -/
theorem IpNativeUnifiedAt.reconfig6_arrives
    {c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st now b}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (s1 : StackDriven.IpState R MB) (q1 : Whole.State)
    (inv1 : IpNativeUnifiedInv c e4 e6 r4 r6 st.groups4 st.groups6 s1 q1)
    (hnow1 : s1.host.now = s.host.now) (haged1 : q1.aged = st.q.aged) (hreasm1 : q1.reasm = st.q.reasm)
    (hredir1 : redirOf s1.host = redirOf s.host) (hpaths1 : q1.paths = st.q.paths)
    (six1 : Configured6) (haddr : six1.addresses = s1.host.six.addresses) (hlen : six1.len = s1.host.six.len)
    (hMtuOk : installedAssigned6 s1 six1 ≠ [] → 1280 ≤ c.mtu.val)
    (hLow : c₀.mtu.val < 1280 → assignedFrom six1 0 = [])
    (v : Whole.Six) (hconf : v.configured = configuredOf six1)
    (hvgw : v.gateway = routerOf six1.gateway) (hvrt : v.router = routerOf six1.router)
    (evW : Whole.Ev)
    (made : v = sixAfterReport st.q.six evW)
    (hlim1 : tableLimits s1.host = tableLimits s.host)
    (hCase : (∃ lp, evW = .linkMtu lp ∧
        q1 = { st.q with linkMtu6 := linkMtuAfter (st.hostConfig c₀).mtu6 st.q.linkMtu6 lp }) ∨
      (∃ ar, evW = .linkAddress ar ∧ q1 = st.q))
    (hB : ipNativeRoutedBelow c₀ (.evolved (.normal evW)) =
      tookBelow RfcFormIpReading.ipReading h (.below b :: Machines.Calls.answer .Done : List IpEv))
    (s2 : StackDriven.IpState R MB)
    (post : Apply6StaticTruncPost { s1 with host := { s1.host with six := six1 } } (callNow now) r6 q1.owed s2)
    (differs : ∀ s3, (ipTakes R MB).arrive s now b = ok (.Done, s3) → s3.host = s2.host → v ≠ st.q.six)
    (run : ∀ s3, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
        (ipMem R MB) s2 = ok s3 →
      (ipTakes R MB).arrive s now b = ok (.Done, s3)) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now b :=
  (atSt.reconfig6_arrives_quiet (l₀ := l) (.refl) s1 q1 inv1 hnow1 haged1 hreasm1 hredir1 hpaths1
    six1 haddr hlen hMtuOk hLow v hconf hvgw hvrt evW made hlim1 hCase hB s2 post differs run).imp (·.1)

end StackGlue.Poll
