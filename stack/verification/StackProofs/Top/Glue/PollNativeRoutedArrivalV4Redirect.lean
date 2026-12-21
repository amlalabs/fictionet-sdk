import StackProofs.Top.Glue.PollNativeRoutedReassembledV4Redirect

/-! Routed native IPv4 Redirect delivery across whole datagrams, retaining
settlement, still-owed bailout, rejection, acceptance, eviction and owed-frame
rerouting. The same import exposes fragmented Redirect delivery and both
native paths retain their exact empty-route projections. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4 IpLayerReroute IpLayerRedirect IpLayerFrontFitting IpLayerPmtu
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole Machines Machines.Calls
open StackEffect.Tx (ipMem)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedArrivalV4Redirect

variable {R MB : Usize}

theorem routed_bind {α β : Type} {x : Result α} {a : α}
    {f : α → Result β} {r : Result β} (run : x = ok a) (rest : f a = r) :
    (do let value ← x; f value) = r := by
  rw [run, bind_ok, rest]

/-- Update `s.reasm` and `q.reasm` inside `IpNativeRoutedInv`. -/
private theorem routed_set_now_preserves_icmp_redir {h h' : StackHost R MB} {now : U64}
    (hs : Host.set_now (ipMem R MB) h now = ok h') :
    h'.icmp = h.icmp ∧ redirOf h' = redirOf h ∧ h'.redirect4_set = h.redirect4_set := by
  unfold Host.set_now at hs; rw [call_time_eq, bind_ok] at hs
  split_ifs at hs <;> (simp only [bind_ok] at hs; have := Result.ok_injective hs; subst this; exact ⟨rfl, rfl, rfl⟩)

/-- Exact `Host.tick` followed by conditional `Host.set_now` on `IpNativeRoutedInv`. -/
theorem native_routed_tick_and_set_now4 {times : IpTimes} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (hinv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) (now : U64) :
    ∃ eff h',
      (do
        let (now1, h1) ← Host.tick (ipMem R MB) s.host now
        if h1.routes4_len != 0#usize then Host.set_now (ipMem R MB) h1 now1 else ok h1) = ok h' ∧
      h'.now = eff ∧ eff.val = max (min now.val (U64.max - 1)) s.host.now.val ∧
      eff.val < U64.max ∧ s.host.now.val ≤ eff.val ∧ h'.limit = s.host.limit ∧ h'.config = s.host.config ∧
      h'.icmp = s.host.icmp ∧ redirOf h' = redirOf s.host ∧ IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := h' } q := by
  obtain ⟨eff, h1, htick⟩ := host_tick_val (ipMem R MB) s.host now; have hh1 := htick.host_eq; subst hh1
  have heff_val : eff.val = max (min now.val (U64.max - 1)) s.host.now.val := by rw [htick.eff_val]; exact Nat.max_comm _ _
  have heff_ge : s.host.now.val ≤ eff.val := by rw [heff_val]; exact Nat.le_max_right _ _
  have heff_lt : eff.val < U64.max := by have := hinv.nowBelowMax; omega
  have hinv1 := hinv.with_now heff_ge heff_lt
  by_cases hr4 : s.host.routes4_len = 0#usize
  · refine ⟨eff, { s.host with now := eff }, ?_, rfl, heff_val, heff_lt, heff_ge, rfl, rfl, rfl, rfl, hinv1⟩
    rw [htick.run, bind_ok]; change (if s.host.routes4_len != 0#usize then _ else _) = _; simp [hr4]
  · have hct_eff : callNow eff = eff := UScalar.eq_of_val_eq (by rw [callNow_val]; omega)
    obtain ⟨h2, hset, hnow2, hlim2, _, _, hinv2⟩ := hinv1.with_set_now eff (by rw [hct_eff])
    obtain ⟨hicmp2, hred2, _⟩ := routed_set_now_preserves_icmp_redir hset
    refine ⟨eff, h2, ?_, hnow2.trans hct_eff, heff_val, heff_lt, heff_ge, hlim2, by rw [hinv2.stored, hinv.stored], hicmp2, hred2, hinv2⟩
    rw [htick.run, bind_ok]; change (if s.host.routes4_len != 0#usize then _ else _) = _
    simp only [show (s.host.routes4_len != 0#usize) = true by simpa using hr4, ↓reduceIte]; exact hset

/-! ## Section 1: Routed `Host.settle_owed` on `IpNativeRoutedInv` -/

private def clearSettleState (s : StackDriven.IpState R MB) : StackDriven.IpState R MB :=
  { s with host := { s.host with redirect4_set := false, last4 := (0#u32, none) } }

private def clearSettleWhole (q : Whole.State) : Whole.State :=
  { q with paths := { q.paths with routes := [] } }

private theorem IpNativeRoutedInv.toNativeCleared {times : IpTimes} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (hinv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) :
    IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 (clearSettleState s) (clearSettleWhole q) where
  memLaws := hinv.memLaws; within := hinv.within; stored := hinv.stored; cfgOk := hinv.cfgOk; pmax := hinv.pmax.frame rfl rfl rfl; addr4 := hinv.addr4; addr6 := hinv.addr6
  groups4Len := hinv.groups4Len; groups4Take := hinv.groups4Take; groups6Len := hinv.groups6Len; groups6Take := hinv.groups6Take
  last4 := fun _ _ h => by simp [clearSettleState] at h
  last4Redir := fun _ => rfl; redirGateway := fun h => by simp [clearSettleState] at h
  routeCache := ⟨fun _ => rfl, hinv.routeCache.last6_valid⟩; slots := hinv.slots; owed := hinv.owed
  icmpCountHalf := hinv.icmpCountHalf; icmpSizeMtu := hinv.icmpSizeMtu; icmpSizeMax := hinv.icmpSizeMax; owedWire := hinv.owedWire
  limit := hinv.limit; limit4 := hinv.limit4; limitLeNow := hinv.limitLeNow; nowBelowMax := hinv.nowBelowMax
  paths := ⟨hinv.paths.failed, hinv.paths.learned, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ _ _ h => by simp [clearSettleState, redirOf] at h)⟩
  ident4Valid := hinv.ident4Valid; ident4Clock := hinv.ident4Clock; ident4Deadline := hinv.ident4Deadline
  sent4Ids := hinv.sent4Ids; heldNone := hinv.heldNone
  routes4Len := hinv.routes4Len; routes4Take := hinv.routes4Take; routes6Len := hinv.routes6Len; routes6Take := hinv.routes6Take
  expiry6Min := hinv.expiry6Min; expiry4Min := hinv.expiry4Min; agedLe := hinv.agedLe
  slotsFrozen := hinv.slotsFrozen; ringFrozen := hinv.ringFrozen; dataRoom := hinv.dataRoom
  reassemblyData4 := hinv.reassemblyData4; sound := hinv.sound; v4Live := hinv.v4Live
  pmtu := hinv.pmtu; pmtu4 := hinv.pmtu4; acquiring4 := hinv.acquiring4
  sixLen := hinv.sixLen; six := hinv.six; sixValid := hinv.sixValid; holdNone := hinv.holdNone

private theorem runs_outTooBig_restore_routes {cfg : HostConfig} {ch : Choices}
    {q0 q1 : Whole.State} {evs : List Whole.Ev} {rs : List RouteEntry}
    (hrun : Machines.Rfc.Runs (· = q0) (Whole.Step cfg ch) evs q1)
    (hevs : ∀ ev ∈ evs, ∃ t f, ev = .outTooBig t f) :
    Machines.Rfc.Runs (· = { q0 with paths := { q0.paths with routes := rs } })
      (Whole.Step cfg ch) evs { q1 with paths := { q1.paths with routes := rs } } := by
  induction hrun with
  | nil h => subst h; exact .nil rfl
  | snoc hpre hstep ih =>
    rename_i es qa qb e
    obtain ⟨t, f, rfl⟩ := hevs e (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨rest, hf⟩ := step_out_too_big_facts hstep
    have hstep' : Whole.Step cfg ch { qa with paths := { qa.paths with routes := rs } }
        (.outTooBig t f) { qb with paths := { qb.paths with routes := rs } } :=
      StepOutTooBigFacts.step {
        owed_head := hf.owed_head, is_ipv6 := hf.is_ipv6
        too_big := hf.too_big, state_eq := by rw [hf.state_eq] }
    exact .snoc (ih fun ev hm => hevs ev (List.mem_append_left _ hm)) hstep'

/-- Arrival checks pending responses directly on `IpNativeRoutedInv` at the
effective call clock, advancing the clock only when an outgrown entry is dropped. -/
structure RoutedArrivalSettlePost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (host : StackHost R MB) (state : Whole.State) (events : List Whole.Ev) (times : IpTimes := .steady c) : Prop where
  run : Host.settle_owed (ipMem R MB) s.host now = ok host
  runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) events state
  timed : ∀ ev ∈ events, (Whole.whole (hostsOfConfig c c.gateway4 e4 g4 g6 q.six) ipChoices).time ev =
    some (max now.val s.host.now.val)
  ordinary : ∀ ev ∈ events, ¬ ev.Reconfig
  keepsRoutes : state.paths.routes = q.paths.routes
  keepsSix : state.six = q.six
  keepsRedirect : redirOf host = redirOf s.host
  keepsLimit : host.limit = s.host.limit
  inv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host } state
  aged : state.aged = host.now.val
  clock_ge : s.host.now.val ≤ host.now.val
  clock_le : host.now.val ≤ max now.val s.host.now.val
  unchanged : events = [] → host = s.host ∧ state = q
  advanced : events ≠ [] → host.now.val = max now.val s.host.now.val
  dropped : events ≠ [] → host.icmp.len.val < s.host.icmp.len.val
  eventsShape : events = [] ∨ ∃ keep4 keep6 drops, drops ≠ [] ∧
    events = .age (max now.val s.host.now.val) keep4 keep6 ::
      drops.map (Whole.Ev.outTooBig (max now.val s.host.now.val))
  left : 0 < host.icmp.len.val → LeftOwed (ipMem R MB) s.host now

/-- Replay `Host.settle_owed` directly on `IpNativeRoutedInv` for arbitrary routes,
default router, and active Redirects. -/
theorem native_settle_owed_for_routed_arrival {times : IpTimes} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (normalized : callNow now = now) (aged : q.aged = s.host.now.val) :
    ∃ host state events, RoutedArrivalSettlePost (times := times) c e4 e6 r4 r6 g4 g6 s q now host state events := by
  let eff := core.cmp.impls.OrdU64.max now s.host.now
  have effVal : eff.val = max now.val s.host.now.val := core.cmp.impls.OrdU64.max_val now s.host.now
  have effGe : s.host.now.val ≤ eff.val := by rw [effVal]; exact Nat.le_max_right _ _
  have nowVal : min now.val (U64.max - 1) = now.val := by rw [← callNow_val, normalized]
  have effLt : eff.val < U64.max := by have := inv.nowBelowMax; omega
  have advancedInv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := { s.host with now := eff } } q :=
    inv.with_now effGe effLt
  obtain ⟨keep4, keep6, qa, age, agedInv, shape⟩ := advancedInv.age_step eff.val (aged ▸ effGe) (le_refl _)
  have sameMax : core.cmp.impls.OrdU64.max now eff = eff :=
    UScalar.eq_of_val_eq (by rw [core.cmp.impls.OrdU64.max_val]; exact Nat.max_eq_right (by rw [effVal]; exact Nat.le_max_left _ _))
  obtain ⟨settled⟩ := ipNativeEvolvedInv_settle_owed now eff.val agedInv.toNativeCleared (fun _ => by
    change qa.aged = max now.val eff.val; rw [← core.cmp.impls.OrdU64.max_val, sameMax, shape])
  obtain ⟨head, frontAt⟩ := settled.frontRun
  have readEntries : (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref s.host.pmtu6 = ok settled.entries := settled.entries_read
  have readActive : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
      settled.entries { «end» := owedCount s.host } = ok settled.active := settled.active_read
  have front : icmp.Icmp.front_fitting (ipMem R MB) s.host.icmp settled.active s.host.payload_max.2
      (eff, s.host.config.path_mtu_expiry_ms.2) = ok (head, settled.ring) := by
    change icmp.Icmp.front_fitting (ipMem R MB) s.host.icmp settled.active s.host.payload_max.2
      (core.cmp.impls.OrdU64.max now eff, s.host.config.path_mtu_expiry_ms.2) = ok (head, settled.ring) at frontAt
    rwa [sameMax] at frontAt
  have effect := native_settle_owed_eq_of_front readEntries readActive front
  have left : 0 < settled.ring.len.val → LeftOwed (ipMem R MB) s.host now :=
    fun nonempty => ⟨settled.entries, settled.active, head, settled.ring, readEntries, readActive, front, nonempty⟩
  by_cases noDrops : settled.drops = []
  · have same : settled.ring = s.host.icmp := settled.settled.same noDrops
    exact ⟨s.host, q, [], {
      run := by rw [effect, same]; simp, runs := .nil rfl, timed := by simp, ordinary := by simp
      keepsRoutes := rfl, keepsSix := rfl, keepsRedirect := rfl, keepsLimit := rfl, inv := inv, aged := aged
      clock_ge := le_refl _, clock_le := Nat.le_max_right _ _, unchanged := fun _ => ⟨rfl, rfl⟩
      advanced := fun h => absurd rfl h, dropped := fun h => absurd rfl h, eventsShape := Or.inl rfl
      left := by simpa only [same] using left }⟩
  · let host := { s.host with icmp := settled.ring, now := eff }
    let state' := { settled.state with paths := { settled.state.paths with routes := q.paths.routes } }
    let events := .age eff.val keep4 keep6 :: settled.drops.map (Whole.Ev.outTooBig eff.val)
    have lenEq : settled.ring.len.val + settled.drops.length = s.host.icmp.len.val := settled.settled.len
    have lengthPos := List.length_pos_iff.mpr noDrops
    have changed : (settled.ring.len != s.host.icmp.len) = true := by
      simp only [bne_iff_ne, ne_eq]; intro same; rw [same] at lenEq; omega
    obtain ⟨clock, _, tick⟩ := host_tick_val (ipMem R MB) { s.host with icmp := settled.ring } now
    have tickVal : clock.val = max s.host.now.val (min now.val (U64.max - 1)) := tick.eff_val
    have tickClock : clock = eff := UScalar.eq_of_val_eq (by rw [tickVal, effVal, nowVal, Nat.max_comm])
    have stateEq := settled.settled.stateEq
    have routesEq : qa.paths.routes = q.paths.routes := by rw [shape]
    have sixEq : qa.six = q.six := by rw [shape]
    have ageEq : qa.aged = eff.val := by rw [shape]
    have qa_restore : { clearSettleWhole qa with paths := { (clearSettleWhole qa).paths with routes := q.paths.routes } } = qa := by
      cases qa; cases ‹HostPaths›; dsimp [clearSettleWhole] at routesEq ⊢; simp [routesEq]
    have runsRestored : Machines.Rfc.Runs (· = qa) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
        (settled.drops.map (Whole.Ev.outTooBig eff.val)) state' := by
      have hlift := runs_outTooBig_restore_routes (rs := q.paths.routes) settled.settled.runs
        (fun ev hm => by obtain ⟨f, _, rfl⟩ := List.mem_map.mp hm; exact ⟨eff.val, f, rfl⟩)
      rwa [qa_restore] at hlift
    have state'_eq : state' = { qa with owed := settled.state.owed } := by
      dsimp only [state']; rw [stateEq]; cases qa; cases ‹HostPaths›; dsimp [clearSettleWhole] at routesEq ⊢; simp [routesEq]
    have inv' : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host } state' := by
      have hsi := settled.inv
      have hring_cnt : settled.ring.count = s.host.icmp.count :=
        UScalar.eq_of_val_eq ((by rw [stateEq] at hsi; exact hsi.ringFrozen.symm : settled.ring.count.val = qa.ring).trans agedInv.ringFrozen)
      rw [state'_eq]; exact { agedInv with
        pmax := agedInv.pmax.frame rfl rfl rfl, owed := hsi.owed
        routeCache := ⟨agedInv.routeCache.last4_empty, agedInv.routeCache.last6_valid⟩
        icmpCountHalf := by show settled.ring.count.val + settled.ring.count.val ≤ _; rw [hring_cnt]; exact agedInv.icmpCountHalf
        icmpSizeMtu := hsi.icmpSizeMtu, icmpSizeMax := hsi.icmpSizeMax, owedWire := hsi.owedWire
        ringFrozen := by show qa.ring = settled.ring.count.val; rw [hring_cnt]; exact agedInv.ringFrozen }
    exact ⟨host, state', events, {
      run := by rw [effect]; simp only [changed, ↓reduceIte]; rw [tick.run, bind_ok, tick.host_eq, tickClock]; rfl
      runs := runs_cons age runsRestored
      timed := fun ev mem => (List.mem_cons.mp mem).elim (fun h => by subst h; exact congrArg some effVal)
        (fun d => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp d; exact congrArg some effVal)
      ordinary := fun ev mem => (List.mem_cons.mp mem).elim (fun h => by subst h; simp [Whole.Ev.Reconfig])
        (fun d => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp d; simp [Whole.Ev.Reconfig])
      keepsRoutes := rfl, keepsSix := by rw [state'_eq]; exact sixEq, keepsRedirect := rfl, keepsLimit := rfl, inv := inv'
      aged := by rw [state'_eq]; exact ageEq, clock_ge := effGe, clock_le := effVal.le
      unchanged := by simp [events], advanced := fun _ => effVal
      dropped := fun _ => by change settled.ring.len.val < s.host.icmp.len.val; omega
      eventsShape := Or.inr ⟨keep4, keep6, settled.drops, noDrops, by dsimp only [events]; rw [← effVal]⟩, left := left }⟩

/-! ## Section 2: Whole-datagram routed IPv4 Redirect delivery (`v4.deliver`) -/

/-- Whole-datagram low-MTU IPv4 Redirect arrival at `IpNativeEvolvedAt` without `noRedir4`. -/
theorem ipNativeEvolvedAt_arrive_v4_redirect_no_noRedir4_of_lt_576 {c₀ : Config} {e4₀ : List Cidr4}
    {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) (low : c₀.mtu.val < 576)
    (noStale4 : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (monoRoutes : (r4 = [] ∧ r6 = []) ∨ s.host.now.val ≤ (callNow now).val)
    (addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link))
    (whole : Whole4 (wire p.val)) (icmp : v4Protocol (wire p.val) = 1)
    (valid : ChecksumVerifies (payload4 (wire p.val))) (length : 8 ≤ (payload4 (wire p.val)).length)
    (redirect : byteAt (payload4 (wire p.val)) 0 = 5)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  have mtu : c.mtu.val < 1280 := by have same : c.mtu = c₀.mtu := (by rw [atSt.cfgBase]); rw [same]; omega
  apply ipNativeEvolvedAt_arrive_v4_silent_icmp_of_lt_576 (plain4 := plain4)
    (full := fun host => host.icmp.len > 0#usize) now p link atSt low addressed whole icmp _
    (ipNativeEvolvedInv_owes_of_leftOwed_of_lt_1280 (plain4 := plain4) atSt.inv mtu now monoRoutes)
  intro header cast taken info _
  obtain ⟨host, state, pre, host', settled, run, result⟩ :=
    native_v4_deliver_redirect (plain4 := plain4) atSt.inv noStale4 (callNow now) (callNow_callNow now) atSt.aged
      link p header taken info.well_formed whole info.clean addressed info.header_len_eq info.total_len_eq
      info.source_eq info.protocol_eq (UScalar.eq_of_val_eq (info.protocol_eq.trans icmp)) info.meaning length valid redirect cast
  refine ⟨host, state, pre, host', ?_, run, ?_⟩
  · by_cases start : s.host.icmp.len > 0#usize
    · exact Or.inl ⟨start, settled⟩
    · have empty : pre = [] := by
        by_contra some
        have := settled.dropped some
        change ¬ 0 < s.host.icmp.len.val at start
        omega
      obtain ⟨sameHost, sameState⟩ := settled.unchanged empty
      exact Or.inr ⟨start, sameHost, sameState, empty⟩
  rcases result with left | ⟨sg, action, paths, owed, selected, step, clock, inv, _, _⟩
  · exact Or.inl left
  · exact Or.inr ⟨sg, action, [], paths, owed, selected, step, clock, inv⟩

end RoutedArrivalV4Redirect

#print axioms native_routed_tick_and_set_now4
#print axioms native_settle_owed_for_routed_arrival
#print axioms ipNativeEvolvedAt_arrive_v4_redirect_no_noRedir4_of_lt_576

end StackGlue.Poll
