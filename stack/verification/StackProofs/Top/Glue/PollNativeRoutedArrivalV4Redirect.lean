import StackProofs.Top.Glue.PollNativeRoutedV4Redirect
import StackProofs.Top.Glue.PollEntryIpNativeArrivalSettle
import StackProofs.Top.Glue.PollEntryIpNativeArrivalV4Icmp
import StackProofs.Top.Glue.PollEntryIpNativeArrivalV4IcmpEntry
import StackProofs.Top.Glue.PollEntryIpNativeArrivalV4Redirect
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV4FragReasm
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Owes

/-! Routed native IPv4 Redirect delivery across both whole-datagram
(`v4.deliver`) and fragmented reassembly (`v4.reassembled`) paths directly on
`IpNativeRoutedInv`, retaining pre-handler `Host.settle_owed`, still-owed
(`LeftOwed`) bailout, rejection, acceptance, eviction, owed-frame rerouting,
and exact empty-route (`r4 = []`) projections without `redirGw4` or `noRedir4`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4 IpLayerReroute IpLayerRedirect IpLayerFrontFitting IpLayerPmtu
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole Machines Machines.Calls
open StackEffect.Tx (ipMem)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedArrivalV4Redirect

variable {R MB : Usize}

private theorem routed_bind {α β : Type} {x : Result α} {a : α}
    {f : α → Result β} {r : Result β} (run : x = ok a) (rest : f a = r) :
    (do let value ← x; f value) = r := by
  rw [run, bind_ok, rest]

/-- Update `s.reasm` and `q.reasm` inside `IpNativeRoutedInv`. -/
theorem IpNativeRoutedInv.with_reasm_eq {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    {rCfg : HostConfig} (hto : ∀ k, timeout rCfg k = timeout (hostOf c e4 e6 g4 g6) k)
    (r1 : IpReasmLowV6 R MB) (qr1 : List (Key × Reassembly)) (hrinv : ReasmInv (ipMem R MB) rCfg r1 qr1)
    (hcnt : r1.count = s.reasm.count) (hdm : r1.data_max = s.reasm.data_max) (hhold : r1.holding = s.reasm.holding)
    (hsound : ∀ k r, (k, r) ∈ qr1 → IpLayerRuns.Sound r)
    (hv4 : ∀ src dst proto id r, (Key.v4 src dst proto id, r) ∈ qr1 → r.abandoned = false) :
    IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r1 } { q with reasm := qr1 } :=
  { hinv with
    pmax := hinv.pmax.frame rfl rfl rfl, routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
    reasm := ⟨rCfg, hto, hrinv⟩, slotsFrozen := by show q.slots = r1.count.val; rw [hcnt]; exact hinv.slotsFrozen
    dataRoom := by show FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) ≤ r1.data_max.val + 20; rw [hdm]; exact hinv.dataRoom
    reassemblyData4 := by show q.reassembly_data4 = some r1.data_max.val; rw [hdm]; exact hinv.reassemblyData4
    sound := hsound, v4Live := hv4, holdNone := by show r1.holding = r1.count; rw [hhold, hcnt]; exact hinv.holdNone }

private theorem routed_set_now_preserves_icmp_redir {h h' : StackHost R MB} {now : U64}
    (hs : Host.set_now (ipMem R MB) h now = ok h') :
    h'.icmp = h.icmp ∧ redirOf h' = redirOf h ∧ h'.redirect4_set = h.redirect4_set := by
  unfold Host.set_now at hs; rw [call_time_eq, bind_ok] at hs
  split_ifs at hs <;> (simp only [bind_ok] at hs; have := Result.ok_injective hs; subst this; exact ⟨rfl, rfl, rfl⟩)

/-- Exact `Host.tick` followed by conditional `Host.set_now` on `IpNativeRoutedInv`. -/
theorem native_routed_tick_and_set_now4 {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) (now : U64) :
    ∃ eff h',
      (do
        let (now1, h1) ← Host.tick (ipMem R MB) s.host now
        if h1.routes4_len != 0#usize then Host.set_now (ipMem R MB) h1 now1 else ok h1) = ok h' ∧
      h'.now = eff ∧ eff.val = max (min now.val (U64.max - 1)) s.host.now.val ∧
      eff.val < U64.max ∧ s.host.now.val ≤ eff.val ∧ h'.limit = s.host.limit ∧ h'.config = s.host.config ∧
      h'.icmp = s.host.icmp ∧ redirOf h' = redirOf s.host ∧ IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q := by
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
    refine ⟨eff, h2, ?_, hnow2.trans hct_eff, heff_val, heff_lt, heff_ge, hlim2, by rw [hinv2.cfgEq, hinv.cfgEq], hicmp2, hred2, hinv2⟩
    rw [htick.run, bind_ok]; change (if s.host.routes4_len != 0#usize then _ else _) = _
    simp only [show (s.host.routes4_len != 0#usize) = true by simpa using hr4, ↓reduceIte]; exact hset

/-! ## Section 1: Routed `Host.settle_owed` on `IpNativeRoutedInv` -/

private def clearSettleState (s : StackDriven.IpState R MB) : StackDriven.IpState R MB :=
  { s with host := { s.host with redirect4_set := false, last4 := (0#u32, none) } }

private def clearSettleWhole (q : Whole.State) : Whole.State :=
  { q with paths := { q.paths with routes := [] } }

private theorem IpNativeRoutedInv.toNativeCleared {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 (clearSettleState s) (clearSettleWhole q) where
  memLaws := hinv.memLaws; cfgEq := hinv.cfgEq; cfgOk := hinv.cfgOk; pmax := hinv.pmax.frame rfl rfl rfl; addr4 := hinv.addr4; addr6 := hinv.addr6
  groups4Len := hinv.groups4Len; groups4Take := hinv.groups4Take; groups6Len := hinv.groups6Len; groups6Take := hinv.groups6Take
  last4 := fun _ _ h => by simp [clearSettleState] at h
  last4Redir := fun _ => rfl; redirGateway := fun h => by simp [clearSettleState] at h
  routeCache := ⟨fun _ => rfl, hinv.routeCache.last6_valid⟩; reasm := hinv.reasm; owed := hinv.owed
  icmpCountHalf := hinv.icmpCountHalf; icmpSizeMtu := hinv.icmpSizeMtu; icmpSizeMax := hinv.icmpSizeMax; owedWire := hinv.owedWire
  limit := hinv.limit; limit4 := hinv.limit4; limitLeNow := hinv.limitLeNow; nowBelowMax := hinv.nowBelowMax
  paths := ⟨hinv.paths.1, hinv.paths.2.1, (fun _ h => nomatch h), (fun _ _ _ _ h => by simp [clearSettleState, redirOf] at h)⟩
  ident4Valid := hinv.ident4Valid; ident4Clock := hinv.ident4Clock; ident4Deadline := hinv.ident4Deadline
  sent4Ids := hinv.sent4Ids; heldNone := hinv.heldNone; anyIpOff := hinv.anyIpOff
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
    (host : StackHost R MB) (state : Whole.State) (events : List Whole.Ev) : Prop where
  run : Host.settle_owed (ipMem R MB) s.host now = ok host
  runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) events state
  timed : ∀ ev ∈ events, (Whole.whole (hostsOfConfig c c.gateway4 e4 g4 g6 q.six) ipChoices).time ev =
    some (max now.val s.host.now.val)
  ordinary : ∀ ev ∈ events, ¬ ev.Reconfig
  keepsRoutes : state.paths.routes = q.paths.routes
  keepsSix : state.six = q.six
  keepsRedirect : redirOf host = redirOf s.host
  keepsLimit : host.limit = s.host.limit
  inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host } state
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

theorem RoutedArrivalSettlePost.toNative_of_empty_r4 {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState R MB}
    {q : Whole.State} {now : U64} {host : StackHost R MB} {state : Whole.State} {events : List Whole.Ev}
    (post : RoutedArrivalSettlePost c e4 e6 [] r6 g4 g6 s q now host state events) :
    NativeArrivalSettlePost c e4 e6 [] r6 g4 g6 s q now host state events :=
  { run := post.run, runs := post.runs, timed := post.timed, ordinary := post.ordinary
    keepsRoutes := post.keepsRoutes, keepsSix := post.keepsSix, keepsRedirect := post.keepsRedirect
    keepsLimit := post.keepsLimit, inv := post.inv.toNative_of_empty_r4, aged := post.aged
    clock_ge := post.clock_ge, clock_le := post.clock_le, unchanged := post.unchanged
    advanced := post.advanced, dropped := post.dropped, eventsShape := post.eventsShape, left := post.left }

/-- Replay `Host.settle_owed` directly on `IpNativeRoutedInv` for arbitrary routes,
default router, and active Redirects. -/
theorem native_settle_owed_for_routed_arrival {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (normalized : callNow now = now) (aged : q.aged = s.host.now.val) :
    ∃ host state events, RoutedArrivalSettlePost c e4 e6 r4 r6 g4 g6 s q now host state events := by
  let eff := core.cmp.impls.OrdU64.max now s.host.now
  have effVal : eff.val = max now.val s.host.now.val := core.cmp.impls.OrdU64.max_val now s.host.now
  have effGe : s.host.now.val ≤ eff.val := by rw [effVal]; exact Nat.le_max_right _ _
  have nowVal : min now.val (U64.max - 1) = now.val := by rw [← callNow_val, normalized]
  have effLt : eff.val < U64.max := by have := inv.nowBelowMax; omega
  have advancedInv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with now := eff } } q :=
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
    have inv' : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host } state' := by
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

/-- Native whole-datagram delivery of a validated IPv4 Redirect directly on
`IpNativeRoutedInv` without `redirGw4` or `noRedir4`, retaining pre-handler
`Host.settle_owed`, still-owed (`LeftOwed`) bailout, rejection, acceptance,
eviction, and `Whole.Step`. -/
theorem native_v4_deliver_redirect_routed {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (now : U64) (normalized : callNow now = now) (aged : q.aged = s.host.now.val)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) (h : fictionet_proto_ip.ipv4.Header)
    (taken : v4.taken_ingress p = ok (some h))
    (hwf : WellFormed4 (wire p.val)) (hwh : Whole4 (wire p.val)) (hclean : Clean4 (wire p.val))
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link))
    (hhl : h.header_len.val = v4HeaderLen (wire p.val)) (htl : h.total_len.val = v4TotalLength (wire p.val))
    (hsrc : h.source.val = v4Src (wire p.val)) (hpr : h.protocol.val = v4Protocol (wire p.val)) (icmp : h.protocol = 1#u8)
    (hmean_ex : ∃ d, ipv4Meaning (wire p.val) = some d ∧ d.payload = payload4 (wire p.val))
    (h8 : 8 ≤ (payload4 (wire p.val)).length) (hcv : ChecksumVerifies (payload4 (wire p.val)))
    (ht5 : byteAt (payload4 (wire p.val)) 0 = 5) (cast : v4.Cast4) :
    let t := max now.val s.host.now.val
    ∃ host state pre host',
      RoutedArrivalSettlePost c e4 e6 r4 r6 g4 g6 s q now host state pre ∧
      v4.deliver (ipMem R MB) s.host now h { cast := cast, link := link } p = ok (.Done, host') ∧
      ((host' = host ∧ LeftOwed (ipMem R MB) s.host now) ∨
        ∃ host1 msg sg action paths owed,
          host1.now.val = t ∧ redirOf host1 = redirOf s.host ∧ state.owed = [] ∧ wire msg.val = payload4 (wire p.val) ∧
          RoutedRedirect4Post c e4 e6 r4 r6 g4 g6 { s with host := host1 } state t (wire p.val)
            (castOf link) h.source msg host' action paths owed sg ∧
          (∀ gw, sg = some gw → ∃ dst, LongestPrefixRoute4 (r4.map toSpecRoute4) dst t (some gw.bv)) ∧
          Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none) ipChoices state
            (.icmp4 t (wire p.val) (castOf link) .none action []) { state with paths := paths, owed := owed } ∧
          host'.now.val = t ∧
          IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host' } { state with paths := paths, owed := owed } ∧
          (r4 = [] ∨ NoStaleRoute4 (redirOf host') paths) ∧ host'.limit.last = s.host.limit.last) := by
  let mem := ipMem R MB; let t := max now.val s.host.now.val
  have hlen : (wire p.val).length = p.length := wire_length p.val
  have hp1v : v4Protocol (wire p.val) = 1 := by rw [← hpr, icmp]; rfl
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  have hhl_tl : v4HeaderLen (wire p.val) ≤ v4TotalLength (wire p.val) := hwf.fields.header_le_total
  have htl_le : v4TotalLength (wire p.val) ≤ p.length := by rw [← hlen]; exact hwf.fields.total_le_len
  obtain ⟨msg, hmsg_op, hmsg_eq, _⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
        { start := h.header_len, «end» := h.total_len } ⦃ sl =>
        sl.val = p.val.slice h.header_len.val h.total_len.val ∧ sl.length = h.total_len.val - h.header_len.val ⦄ by
    step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
  have hmsg_w : wire msg.val = payload4 (wire p.val) := by
    rw [hmsg_eq, hhl, htl]; unfold payload4 slice v4HeaderLen; simp only [List.slice, wire_take, wire_drop]
  have hmsg_wlen : (payload4 (wire p.val)).length = msg.length := by rw [← hmsg_w, wire_length]
  obtain ⟨csum, hcsum_op, hcsum_iff⟩ := ok_of_spec (IpCodecWire.checksum_verifies msg)
  have hcsum_cv : csum.val = 0 ↔ ChecksumVerifies (payload4 (wire p.val)) := by rw [← hmsg_w]; exact hcsum_iff
  have h8m : 8 ≤ msg.length := by omega
  have sumZero : csum = 0#u16 := UScalar.eq_of_val_eq (hcsum_cv.mpr hcv)
  have notShort : ¬ (Slice.len msg < 8#usize) := by change ¬ msg.length < 8; omega
  obtain ⟨kind, hkind_op, hkind_eq⟩ := slice_idx_ok msg 0#usize 0 rfl (by omega)
  obtain ⟨code, hcode_op, _⟩ := slice_idx_ok msg 1#usize 1 rfl (by omega)
  have hbt0 : byteAt (payload4 (wire p.val)) 0 = kind.val := by
    rw [← hmsg_w, hkind_eq]; unfold byteAt wire
    simp [List.getElem?_eq_getElem (show 0 < msg.val.length by simpa [Slice.length] using (show 0 < msg.length by omega))]
  have kindEq : kind = 5#u8 := UScalar.eq_of_val_eq (hbt0.symm.trans ht5)
  let redirectK : StackHost R MB → Result (fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8)) (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken × StackHost R MB) := fun hx => do
    let (now1, host2) ← Host.tick mem hx now
    let host3 ← if host2.routes4_len != 0#usize then Host.set_now mem host2 now1 else ok host2
    let host4 ← v4.handle_redirect mem host3 h.source msg; ok (fictionet_core.layer.Arrival.Done, host4)
  have deliveryPrefix : v4.deliver mem s.host now h { cast := cast, link := link } p =
      (if s.host.icmp.len > 0#usize then do
        let host ← Host.settle_owed mem s.host now
        if host.icmp.len > 0#usize then ok (.Done, host) else redirectK host
      else redirectK s.host) := by
    unfold v4.deliver v4.icmp
    simp only [hicmp_n, icmp, ↓reduceIte, taken, bind_ok, hmsg_op, hcsum_op, sumZero, notShort,
      decide_false, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, hkind_op, hcode_op, kindEq]; rfl
  obtain ⟨host, state, pre, settled⟩ := native_settle_owed_for_routed_arrival hinv now normalized aged
  have settledRun : Host.settle_owed mem s.host now = ok host := settled.run
  have normalizedVal : min now.val (U64.max - 1) = now.val := by rw [← callNow_val, normalized]
  have noStale : r4 = [] ∨ NoStaleRoute4 (redirOf host) state.paths := by
    unfold NoStaleRoute4 at *; rw [settled.keepsRedirect, settled.keepsRoutes]; exact hns
  by_cases left : 0#usize < host.icmp.len
  · have start : 0#usize < s.host.icmp.len := by
      change 0 < host.icmp.len.val at left; change 0 < s.host.icmp.len.val
      by_cases noEvents : pre = []
      · rw [← (settled.unchanged noEvents).1]; exact left
      · have := settled.dropped noEvents; omega
    exact ⟨host, state, pre, host, settled, by rw [deliveryPrefix, ite_eq_left start]; exact routed_bind settledRun (ite_eq_left left),
      Or.inl ⟨rfl, settled.left left⟩⟩
  · have hzero : host.icmp.len.val = 0 := by change ¬ 0 < host.icmp.len.val at left; omega
    obtain ⟨eff, host1, ticks, clock, effVal, _, _, limit, _, ring, redirect, beforeRedirect⟩ := native_routed_tick_and_set_now4 settled.inv now
    have atTime : host1.now.val = t := by
      have lower := settled.clock_ge; have upper := settled.clock_le
      rw [clock, effVal, normalizedVal]; change max now.val host.now.val = max now.val s.host.now.val; omega
    have noStale' : r4 = [] ∨ NoStaleRoute4 (redirOf host1) state.paths := by rw [redirect]; exact noStale
    have emptyOwed : state.owed = [] := List.eq_nil_of_length_eq_zero (by rw [beforeRedirect.owed.frames_len, ring]; exact hzero)
    obtain ⟨d, meaning, payload⟩ := hmean_ex
    obtain ⟨host', action, paths, owed, sg, redirected⟩ :=
      native_v4_handle_redirect_routed beforeRedirect noStale' (wire p.val) hwf hwh hclean hp1v
        (castOf link) haddr d meaning payload h.source hsrc msg hmsg_w h8m hcv ht5 t
    have redirectRun : redirectK host = ok (.Done, host') := by
      obtain ⟨_, _, tick⟩ := host_tick_val mem host now
      have assoc : ∀ {β : Type} (f : StackHost R MB → Result β),
          (do let (now1, host0') ← Host.tick mem host now
              let host2 ← (if host0'.routes4_len != 0#usize then Host.set_now mem host0' now1 else ok host0')
              f host2) =
          ((do let (now1, host0') ← Host.tick mem host now
               if host0'.routes4_len != 0#usize then Host.set_now mem host0' now1 else ok host0') >>= f) :=
        fun f => by rw [tick.run, bind_ok, bind_ok]; rfl
      dsimp only [redirectK]; rw [assoc, ticks, bind_tc_ok, redirected.run]; simp only [bind_ok]
    have run : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, host') := by
      rw [deliveryPrefix]
      by_cases start : 0#usize < s.host.icmp.len
      · rw [ite_eq_left start]; exact routed_bind settledRun ((ite_eq_right left).trans redirectRun)
      · have noEvents : pre = [] := by by_contra hne; have := settled.dropped hne; change ¬ 0 < s.host.icmp.len.val at start; omega
        simp only [start, ↓reduceIte]; rw [← (settled.unchanged noEvents).1]; exact redirectRun
    have recv : RecvIcmp4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none) (wire p.val) (castOf link) .none :=
      RecvIcmp4QuotedFields.none_of fun quoted => by
        have quote := quoted.error_quote; rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at quote; cases quote
    refine ⟨host, state, pre, host', settled, run, Or.inr
      ⟨host1, msg, sg, action, paths, owed, atTime, redirect.trans settled.keepsRedirect, emptyOwed, hmsg_w, redirected, ?_, ?_, ?_, redirected.inv, redirected.no_stale noStale', ?_⟩⟩
    · intro gw isGateway; change ∃ dst, LongestPrefixRoute4 (r4.map toSpecRoute4) dst t (some gw.bv)
      rw [← atTime]; exact redirected.route_ok gw isGateway
    · exact StepIcmp4Facts.step (paths := paths) (owed' := owed) {
        icmp_protocol := hp1v, accepted := ⟨⟨hwf, hwh, haddr, hclean⟩, taken_source_route_allowed taken⟩
        recv_icmp := recv, answer := redirected.answer, rerouted := (redirected.rerouted_empty_owed emptyOwed).2
        state_eq := by simp [RfcFormIpReading.ipHostChoices] }
    · exact (congrArg (fun time : U64 => time.val) redirected.now_kept).trans atTime
    · rw [redirected.limit_last]; exact congrArg (fun lim => lim.last) (limit.trans settled.keepsLimit)

/-- Whole-datagram low-MTU IPv4 Redirect arrival at `IpNativeEvolvedAt` without `noRedir4`. -/
theorem ipNativeEvolvedAt_arrive_v4_redirect_no_noRedir4_of_lt_576 {c₀ : Config} {e4₀ : List Cidr4}
    {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) (low : c₀.mtu.val < 576)
    (noStale4 : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (redirGw4 : r4 = [] ∨ (c.gateway4 ≠ 0#u32 ∧ bcastHop4 e4 c.gateway4 = false))
    (monoRoutes : (r4 = [] ∧ r6 = []) ∨ s.host.now.val ≤ (callNow now).val)
    (addressed : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link))
    (whole : Whole4 (wire p.val)) (icmp : v4Protocol (wire p.val) = 1)
    (valid : ChecksumVerifies (payload4 (wire p.val))) (length : 8 ≤ (payload4 (wire p.val)).length)
    (redirect : byteAt (payload4 (wire p.val)) 0 = 5) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  have mtu : c.mtu.val < 1280 := by have same : c.mtu = c₀.mtu := (by rw [atSt.cfgBase]); rw [same]; omega
  apply ipNativeEvolvedAt_arrive_v4_silent_icmp_of_lt_576 now p link atSt low addressed whole icmp _
    (ipNativeEvolvedInv_owes_of_leftOwed_of_lt_1280 atSt.inv mtu now monoRoutes)
  intro header cast taken info _
  obtain ⟨host, state, pre, host', settled, run, result⟩ :=
    native_v4_deliver_redirect atSt.inv noStale4 redirGw4 (callNow now) (callNow_callNow now) atSt.aged
      link p header taken info.well_formed whole info.clean addressed info.header_len_eq info.total_len_eq
      info.source_eq info.protocol_eq (UScalar.eq_of_val_eq (info.protocol_eq.trans icmp)) info.meaning length valid redirect cast
  refine ⟨host, state, pre, host', settled, run, ?_⟩
  rcases result with left | ⟨sg, action, paths, owed, selected, step, clock, inv, _, _⟩
  · exact Or.inl left
  · exact Or.inr ⟨sg, action, [], paths, owed, selected, step, clock, inv⟩

/-! ## Section 3: Reassembled routed IPv4 Redirect delivery (`v4.reassembled`) -/

/-- Outcome of `v4.reassembled` completing a fragmented IPv4 Redirect on `IpNativeRoutedInv`. -/
structure RoutedReassembledRedirectPost (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64) (t : Nat)
    (atIdx : Usize) (k : Key) (s' : StackDriven.IpState R MB) : Prop where
  run : v4.reassembled (ipMem R MB) s now atIdx = ok (.Done, s')
  state_fields : s' = { s with host := s'.host, reasm := s'.reasm }
  limit_last : s'.host.limit.last = s.host.limit.last
  now_kept : s'.host.now = s.host.now
  outcome :
    (∃ w link, s'.host = s.host ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices { q with held := some k }
        (.completeReasm4 k w link .none) { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) } ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) } ∧
      (r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths → r4 = [] ∨ NoStaleRoute4 (redirOf s'.host) q.paths)) ∨
    (∃ w link sender msg act st' owed' sgQuoted,
      RoutedRedirect4Post c e4 e6 r4 r6 g4 g6 { s with reasm := s'.reasm }
        { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) } t w link sender msg s'.host act st' owed' sgQuoted ∧
      (q.owed = [] → Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sgQuoted none) ipChoices
        { q with held := some k } (.completeReasmIcmp4 t k w link .none act [])
        { q with paths := st', owed := owed', reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) }) ∧
      (r4 = [] → sgQuoted = none ∧ Whole.Step (hostOf c e4 e6 g4 g6) ipChoices
        { q with held := some k } (.completeReasmIcmp4 t k w link .none act [])
        { q with paths := st', owed := owed', reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) }))

/-- Native `v4.reassembled` completing a fragmented IPv4 Redirect on `IpNativeRoutedInv`
without `redirGw4` or `noRedir4`, supporting nonempty `q.owed` and eviction rerouting. -/
theorem native_v4_reassembled_redirect_routed {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    {rCfg : HostConfig} (hto : ∀ k0, timeout rCfg k0 = timeout (hostOf c e4 e6 g4 g6) k0)
    (hreasm : ReasmInv (ipMem R MB) rCfg s.reasm q.reasm)
    (now : U64) (t : Nat) (atIdx : Usize) (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length) (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4) (k : Key) (r : Reassembly) (z : Zero)
    (hmem : (k, r) ∈ q.reasm) (hmatch : SlotMatches rCfg s.reasm.data_max.val bs atIdx.val (ss.val[atIdx.val]'hvl) k r)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN) (hfin : Finished r (ss.val[atIdx.val]'hvl).total.val z)
    (hreasm_body : Reassembles r.fragments (ss.val[atIdx.val]'hvl).total.val
      (wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val)))
    (hredir_full : ∀ ecnVal,
      let body0 := wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val)
      let full := reassembledEcn4 z.header body0.length ecnVal ++ body0
      v4Protocol full = 1 ∧ 8 ≤ (payload4 full).length ∧ ChecksumVerifies (payload4 full) ∧ byteAt (payload4 full) 0 = 5) :
    ∃ s', RoutedReassembledRedirectPost c e4 e6 r4 r6 g4 g6 s q now t atIdx k s' := by
  let mem := ipMem R MB; let sl := ss.val[atIdx.val]'hvl
  let qrRest := q.reasm.filter (fun e => decide (e.1 ≠ k))
  let c1280 : Config := { c with mtu := 1280#usize }
  have hok1280 : ConfigOk c1280 e4 e6 g4 g6 := hinv.cfgOk.toConfigOkWithMtu1280
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨hvl0, hslot⟩ := reasm_slot_spec mem s.reasm atIdx hreasm.wf hat ss hss
  have hsl0 : ss.val[atIdx.val]'hvl0 = sl := rfl; rw [hsl0] at hslot
  have hnf_sl : ∀ ss0, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss0 →
      ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
    intro ss0 hss0 _; rw [hss, Result.ok.injEq] at hss0; subst hss0; change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
  obtain ⟨hvl1, unit, backU, hmut_post⟩ := reasm_unit_mut_spec mem s.reasm atIdx hreasm.wf hat hnf_sl ss bs hss hbs
  have hu_val := hmut_post.val_eq; have hu_len := hmut_post.len_eq
  have hsl1 : ss.val[atIdx.val]'hvl1 = sl := rfl; rw [hsl1] at hu_val hu_len
  simp only [show sl.total ≠ reasm.UNKNOWN from htot_ne, ↓reduceIte] at hu_val hu_len
  have hk_v4 : ∃ sv dv pr i, k = .v4 sv dv pr i := by
    have hk := hmatch.keyEq; unfold keyOf at hk; rw [hv4] at hk; exact ⟨_, _, _, _, hk⟩
  have hG := hmatch.gathering hgath
  obtain ⟨_, _, hlg_eq, hv4_m⟩ := hG.zero_kept z hfin.2.2; rw [hv4] at hv4_m
  obtain ⟨hsh_w, h20, h60, _, _, _, _, _, _, _, _, _, _, _, _, hecn_first⟩ := hv4_m
  change 20 ≤ sl.head.val at h20; change sl.head.val ≤ 60 at h60
  have hwf_s := hreasm.wf; obtain ⟨ss0, bs0, hsl0⟩ := hwf_s.memSlices
  have hss0 := hsl0.slots_ref; have hbs0 := hsl0.memory_ref
  rw [hss, Result.ok.injEq] at hss0; subst hss0; rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hhold_ne : s.reasm.holding.val ≠ atIdx.val := fun heq => by
    have hh := (hsl0.held_iff atIdx.val hat).mpr heq.symm; change sl.phase = .Held at hh; rw [hgath] at hh; cases hh
  obtain ⟨_, hact_qr, hqr_act⟩ := hreasm.matchSlices ss bs hss hbs
  have hpw_rest : qrRest.Pairwise (fun a b => a.1 ≠ b.1) := pairwise_filter hreasm.pairwise k
  have htot_le : sl.total.val ≤ s.reasm.data_max.val :=
    ((hsl0.slot_wf atIdx.val hat).totalBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc)).resolve_left htot_ne |>.2
  let body := wire (slotDataBytes bs s.reasm.data_max.val atIdx.val sl.total.val)
  have hlen_bs : slotBase s.reasm.data_max.val atIdx.val + 128 + sl.total.val ≤ bs.val.length := by
    have hsb : (atIdx.val + 1) * slotBytesNat s.reasm.data_max.val ≤ bs.length :=
      Nat.le_trans (Nat.mul_le_mul_right _ hat) hsl0.memory_fit
    have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by unfold ceilDiv8; have := hwf_s.dataMaxAligned; omega
    unfold slotBase slotBytesNat at hsb ⊢; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil]
    simpa [Slice.length] using (show _ ≤ bs.length by omega)
  have hunit_app : wire unit.val = z.header ++ body := by
    rw [hu_val, slotUnitBytes_eq_append bs s.reasm.data_max.val atIdx.val sl.head.val sl.total.val (by omega) hlen_bs, wire_append, hsh_w]
  have hzh_len : z.header.length = sl.head.val := by
    have := congrArg List.length hsh_w; rw [wire_length] at this; unfold slotHeadBytes at this; rw [List.slice_length] at this
    change min (bs.val.length - (slotBase s.reasm.data_max.val atIdx.val + 128 - sl.head.val))
      (slotBase s.reasm.data_max.val atIdx.val + 128 - (slotBase s.reasm.data_max.val atIdx.val + 128 - sl.head.val)) = z.header.length at this; omega
  have hbody_len : body.length = sl.total.val := hreasm_body.1
  have hwire_len : z.header.length + sl.total.val ≤ 65535 := by have := hwf_s.dataMaxBound; omega
  obtain ⟨b1, hb1, hb1v⟩ := slice_idx_ok unit 1#usize 1 rfl (by omega)
  have hfirst_in : b1.val % 4 ∈ r.fragments.map Fragment.ecn := by
    have h1 : byteAt (wire unit.val) 1 = b1.val := by
      rw [hb1v]; unfold byteAt wire; simp [List.getElem?_eq_getElem (show 1 < unit.val.length by show 1 < unit.length; omega)]
    rw [hunit_app] at h1; unfold byteAt at h1; rw [List.getElem?_append_left (by omega)] at h1; rw [← h1]; exact hecn_first
  obtain ⟨ecn, hecn_op, hecn_rfc⟩ := ecn_rfc (r.fragments.map Fragment.ecn) sl.ecn b1 hG.ecn_eq hfirst_in (fun ⟨h0, h3⟩ => by
    have hbit0 : sl.ecn.val.testBit 0 = true := by rw [hG.ecn_eq, testBit_fold]; simp [h0]
    have hbit3 : sl.ecn.val.testBit 3 = true := by rw [hG.ecn_eq, testBit_fold]; simp [h3]
    have h9 : sl.ecn.val &&& 9 = 9 := Nat.eq_of_testBit_eq fun j => by
      rw [Nat.testBit_and]; rcases j with _ | _ | _ | _ | j
      · simp [hbit0]
      · simp [show (9 : Nat).testBit 1 = false by decide]
      · simp [show (9 : Nat).testBit 2 = false by decide]
      · simp [hbit3]
      · have hlt : 9 < 2 ^ (j + 4) := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 4 ≤ j + 4 by omega); omega
        simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
    exact hG.ecn_no_mix h9)
  obtain ⟨unit1, hrejoin⟩ := ipv4_rejoin_eq_reassembledEcn4 unit sl.head ecn z.header body hunit_app hzh_len h20 h60 (by omega) hecn_rfc.1
  have hfull_eq := hrejoin.bytes; rw [hbody_len] at hfull_eq
  have hrf := hredir_full ecn.val; dsimp only at hrf; rw [← hrejoin.bytes] at hrf
  obtain ⟨hp1v, h8, hcv, ht5⟩ := hrf
  have hfit_lim : FitsReassembly4 (hostOf c e4 e6 g4 g6) q.reassembly_data4 z.header.length sl.total.val := by
    unfold FitsReassembly4; rw [hinv.reassemblyData4]; exact ⟨htot_le, hwire_len⟩
  let r_mut := backU unit1
  obtain ⟨hwf_m, hslots_m, hcnt_m, hdm_m, hhold_m, _, hunit_m, bs_m, hbs_m, hbs_ml, _, hother_m⟩ :=
    hmut_post.write_back unit1 hrejoin.length_eq
  obtain ⟨ou, hheld_op, hheld_post⟩ := v4_held_native_spec c e4 e6 g4 g6 s.host hinv.cfgEq hinv.cfgOk hinv.anyIpOff
    s4 hs4 hs4le hs4eq hinv.groups4Len hinv.groups4Take sl.cast unit1 hrejoin.whole
  have hprefix := IpEffect.reassembled_eq mem s now atIdx hslot hmut_post.ok_eq hb1 hecn_op hrejoin.run (r_mut := r_mut) rfl hunit_m hheld_op
  have hou_none : ou = none := by
    cases ou with | none => rfl | some u =>
      exfalso; rcases hheld_post.handed_up with ⟨hne, _⟩ | herr; · exact hne hp1v
      · obtain ⟨_, hrecv, ⟨_, _, rfl, _⟩, _⟩ := herr.error; obtain ⟨hf⟩ := hrecv.error_fields
        have heq4 := hf.error_quote; rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
  subst hou_none
  obtain ⟨ss', bs'0, hsl'⟩ := hwf_m.memSlices
  have hss'_eq : ss' = ss := Result.ok_injective (hsl'.slots_ref.symm.trans (by rw [hslots_m]; exact hss))
  have hbs'_eq : bs'0 = bs_m := Result.ok_injective (hsl'.memory_ref.symm.trans hbs_m); subst ss'; subst bs'0
  obtain ⟨r1, hfree_post⟩ := reasm_free_other_spec mem rCfg r_mut qrRest atIdx hwf_m.laws
    hwf_m.dataMaxBound hwf_m.dataMaxAligned hwf_m.holdingBound (by rw [hcnt_m]; exact hat) (by rw [hhold_m]; exact hhold_ne) hpw_rest
    ⟨ss, bs_m, by rw [hslots_m]; exact hss, hbs_m, hsl'.count_le, hsl'.memory_fit, hsl'.slot_wf,
      fun i hi _ => hsl'.held_iff i hi, hsl'.keys_distinct,
      fun i hi hilen hne hact => by
        rw [hcnt_m] at hi; obtain ⟨q0, hm0, hmt0⟩ := hact_qr i hi hilen hact
        have hkne : keyOf (ss.val[i]'hilen).key ≠ k := fun heq =>
          hsl0.keys_distinct i atIdx.val hi hat hne hact (by change sl.phase.isActive = true; rw [hgath]; rfl)
            (keyOf_inj hmt0.keyCanon hmatch.keyCanon (heq.trans hmatch.keyEq))
        refine ⟨q0, List.mem_filter.mpr ⟨hm0, decide_eq_true hkne⟩, ?_⟩
        rw [hdm_m]; have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
          have := hsl0.memory_fit; simp only [Slice.length] at this; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) this
        exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs_ml (hother_m i hne) hmt0,
      fun k0 q0 hm0 => by
        simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm0
        obtain ⟨i, hi, hilen, hact, hmt0⟩ := hqr_act k0 q0 hm0.1
        have hne : i ≠ atIdx.val := fun heq => hm0.2 (by subst heq; exact hmt0.keyEq.trans hmatch.keyEq.symm)
        refine ⟨i, by rw [hcnt_m]; exact hi, hilen, hne, hact, ?_⟩
        rw [hdm_m]; have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
          have := hsl0.memory_fit; simp only [Slice.length] at this; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) this
        exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs_ml (hother_m i hne) hmt0⟩
  have hc1 : r1.count = s.reasm.count := hfree_post.count_eq.trans hcnt_m
  have hd1 : r1.data_max = s.reasm.data_max := hfree_post.data_max_eq.trans hdm_m
  have hh1 : r1.holding = r1.count := by rw [hfree_post.holding_eq, hhold_m, hc1]; exact hinv.holdNone
  have hinv_drop : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r1 } { q with reasm := qrRest } :=
    hinv.with_reasm_eq hto r1 qrRest hfree_post.inv hc1 hd1 (by rw [hh1, hc1, ← hinv.holdNone])
      (fun k0 r0 hm => hinv.sound k0 r0 (List.mem_filter.mp hm).1)
      (fun a b c d r0 hm => hinv.v4Live a b c d r0 (List.mem_filter.mp hm).1)
  have hfree := hfree_post.ok_eq
  have hdrop_none : ¬ Accepted4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) →
      v4.reassembled mem s now atIdx = ok (.Done, { s with reasm := r1 }) →
      ∃ s', RoutedReassembledRedirectPost c e4 e6 r4 r6 g4 g6 s q now t atIdx k s' := fun hna hrun => by
    have hstep_n : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.completeReasm4 k (wire unit1.val) (castOf sl.cast) .none) { q with reasm := qrRest } :=
      StepCompleteReasm4Facts.step {
        r := r, n := sl.total.val, z := z, body := body, code := ecn.val, mem := hmem, key_v4 := hk_v4
        finished := hfin, fits := hfit_lim, reassembles := hreasm_body, ecn := hecn_rfc, full_eq := hfull_eq
        link_group := hlg_eq.symm, recv := fun h => hna h.1, not_accepted_icmp := fun h => hna h.2
        state_eq := by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn] }
    exact ⟨{ s with reasm := r1 }, {
      run := hrun, state_fields := rfl, limit_last := rfl, now_kept := rfl
      outcome := Or.inl ⟨wire unit1.val, castOf sl.cast, rfl, IpLayerRuns.step_completeReasm4_held hinv.heldNone hstep_n, hinv_drop, id⟩ }⟩
  obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_spec unit1)
  cases ot with
  | none =>
    exact hdrop_none (fun hacc => htaken ⟨hacc.1, hacc.2.2.2⟩)
      (by rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hot, bind_ok, r_mut, hfree])
  | some h1 =>
    have htk1 : TakenPost _ _ := htaken
    have hwf1 := htk1.well_formed; have hclean1 := htk1.clean; have hmean1_ex := htk1.meaning
    have hhl1 := htk1.header_len_eq; have htl1 := htk1.total_len_eq
    have hpr1 := htk1.protocol_eq; have hsrc1 := htk1.source_eq; have hdst1 := htk1.destination_eq
    have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
    have hp1 : h1.protocol = 1#u8 := UScalar.eq_of_val_eq (hpr1.trans hp1v)
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
      (addressed4_spec mem c1280 e4 e6 g4 g6 hok1280 s.host s4 hs4 hs4le hs4eq
        hinv.groups4Len hinv.groups4Take (by rw [hinv.cfgEq]; exact hinv.anyIpOff) (by rw [hinv.cfgEq])
        h1.source h1.destination sl.cast)
    have haddr_iff := addressed4_iff_spec c1280 e4 e6 g4 g6 hok1280 (wire unit1.val) hwf1.1
      h1.source h1.destination hsrc1 hdst1 sl.cast
    rw [← hac_eq] at haddr_iff
    have hmtu_addr := hostOf_with_mtu_addressed4 c 1280#usize e4 e6 g4 g6 (wire unit1.val) (castOf sl.cast)
    by_cases hac_not : ac = .Not
    · exact hdrop_none (fun hacc => haddr_iff.1.mpr (hmtu_addr.mpr hacc.2.2.1) hac_not)
        (by rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hot, bind_ok, hicmp_n, hp1, hac, hac_not, IpEffect.castNot, r_mut, hfree])
    · have haddr1 : Addressed4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) := hmtu_addr.mp (haddr_iff.1.mp hac_not)
      have hacc1 : Accepted4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) := ⟨hwf1, hrejoin.whole, haddr1, hclean1⟩
      have hhl_tl1 : h1.header_len.val ≤ h1.total_len.val := by rw [hhl1, htl1]; exact hwf1.fields.header_le_total
      have htl_le1 : h1.total_len.val ≤ unit1.length := by have := hwf1.fields.total_le_len; rw [wire_length] at this; rw [htl1]; exact this
      obtain ⟨msg, hmsg_op, hmsg_eq, _⟩ := ok_of_spec (show
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) unit1
            { start := h1.header_len, «end» := h1.total_len } ⦃ sl0 =>
            sl0.val = unit1.val.slice h1.header_len.val h1.total_len.val ∧
            sl0.length = h1.total_len.val - h1.header_len.val ⦄ by step as ⟨sl0, h1s, h2s⟩; exact ⟨h1s, h2s⟩)
      have hmsg_w : wire msg.val = payload4 (wire unit1.val) := by
        rw [hmsg_eq, hhl1, htl1]; unfold payload4 slice v4HeaderLen; simp only [List.slice, wire_take, wire_drop]
      have hmsg_wlen : (payload4 (wire unit1.val)).length = msg.length := by rw [← hmsg_w, wire_length]
      have h8m : 8 ≤ msg.length := by omega
      obtain ⟨csum, hcsum_op, hcsum_iff⟩ := ok_of_spec (IpCodecWire.checksum_verifies msg)
      have hcsum_cv : csum.val = 0 ↔ ChecksumVerifies (payload4 (wire unit1.val)) := by rw [← hmsg_w]; exact hcsum_iff
      have hcsum0 : csum = 0#u16 := UScalar.eq_of_val_eq (hcsum_cv.mpr hcv)
      have hmatch_not : IpEffect.castNot ac = ok false := by cases ac <;> first | exact absurd rfl hac_not | rfl
      have hok_mc_t : ((Slice.len msg >= 8#usize) && (csum = 0#u16)) = true := by
        simp [show Slice.len msg >= 8#usize from by show 8 ≤ msg.length; omega, hcsum0]
      obtain ⟨kind, hkind_op, hkind_eq⟩ := slice_idx_ok msg 0#usize 0 rfl (by omega)
      obtain ⟨code, hcode_op, _⟩ := slice_idx_ok msg 1#usize 1 rfl (by omega)
      have hbt0 : byteAt (payload4 (wire unit1.val)) 0 = kind.val := by
        rw [← hmsg_w, hkind_eq]; unfold byteAt wire
        simp [List.getElem?_eq_getElem (show 0 < msg.val.length by simpa [Slice.length] using (show 0 < msg.length by omega))]
      have hk5 : kind = 5#u8 := UScalar.eq_of_val_eq (hbt0.symm.trans ht5)
      have hb3_eval : IpEffect.castOurs ac = ok (decide (ac = .Ours)) := by cases ac <;> simp [IpEffect.castOurs]
      have hcond8_f : (((kind = 8#u8) && (code = 0#u8)) && decide (ac = .Ours)) = false := by simp [hk5]
      obtain ⟨d_m, hdm, hdm_pay⟩ := hmean1_ex
      obtain ⟨h', act, st', owed', sg4, hred⟩ :=
        native_v4_handle_redirect_routed hinv_drop hns (wire unit1.val) hwf1 hrejoin.whole hclean1 hp1v
          (castOf sl.cast) haddr1 d_m hdm hdm_pay h1.source hsrc1 msg hmsg_w h8m hcv ht5 t
      have hrun_red : v4.reassembled mem s now atIdx = ok (.Done, { s with host := h', reasm := r1 }) := by
        have hrr : v4.handle_redirect mem s.host h1.source msg = ok h' := hred.run
        rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          hot, bind_ok, hicmp_n, hp1, hac, hmatch_not, hmsg_op, hcsum_op, hok_mc_t,
          hkind_op, hcode_op, hb3_eval, hcond8_f]
        simp only [hk5, ↓reduceIte, bind_ok, r_mut, hfree]; rw [hrr, bind_ok]
      have hri_none : ∀ sg0, RecvIcmp4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg0 none) (wire unit1.val) (castOf sl.cast) .none :=
        fun _ => RecvIcmp4QuotedFields.none_of fun hq => by
          have heq4 := hq.error_quote; rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
      have hstep_mk : ∀ sg0, Whole.Rerouted (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg0 none) st' q.owed owed' →
          Answer4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg0 none) ipChoices t q.paths (wire unit1.val) (castOf sl.cast) act [] st' →
          Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg0 none) ipChoices { q with held := some k }
            (.completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act [])
            { q with paths := st', owed := owed', reasm := qrRest } := fun sg0 hrer hans =>
        IpLayerRuns.step_completeReasmIcmp4_held hinv.heldNone (StepCompleteReasmIcmp4Facts.step {
          r := r, n := sl.total.val, z := z, body := body, code := ecn.val, mem := hmem, key_v4 := hk_v4
          finished := hfin, fits := hfit_lim, reassembles := hreasm_body, ecn := hecn_rfc, full_eq := hfull_eq
          link_group := hlg_eq.symm, icmp_protocol := hp1v, accepted := hacc1, recv_icmp := hri_none sg0
          paths := st', owed' := owed', answer := hans, rerouted := hrer
          state_eq := by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn, RfcFormIpReading.ipHostChoices] })
      exact ⟨{ s with host := h', reasm := r1 }, {
        run := hrun_red, state_fields := rfl, limit_last := hred.limit_last, now_kept := hred.now_kept
        outcome := Or.inr ⟨wire unit1.val, castOf sl.cast, h1.source, msg, act, st', owed', sg4, hred,
          fun hq => hstep_mk sg4 (hred.rerouted_empty_owed hq).2 hred.answer,
          fun hr4 => by obtain ⟨hsg, hrer⟩ := hred.rerouted_empty_r4 hr4; subst hsg; exact ⟨rfl, hstep_mk none hrer hred.answer⟩⟩ }⟩

/-- Empty-route (`r4 = []`) projection recovering `V4ReassembledNativePost`. -/
theorem RoutedReassembledRedirectPost.toNative_of_empty_r4 {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState R MB}
    {q : Whole.State} {now : U64} {t : Nat} {atIdx : Usize} {k : Key} {s' : StackDriven.IpState R MB}
    (post : RoutedReassembledRedirectPost c e4 e6 [] r6 g4 g6 s q now t atIdx k s') :
    V4ReassembledNativePost c e4 e6 [] r6 g4 g6 s q now t atIdx k .Done s' where
  run := post.run; limit_last := post.limit_last; now_kept := post.now_kept
  outcome := Or.inr ⟨rfl, by
    rcases post.outcome with ⟨w, link, _, hstep, hinv, hns⟩ | ⟨w, link, _, _, act, st', owed', sg, hred, _, hr4⟩
    · exact ⟨.completeReasm4 k w link .none, none, { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) },
        { not_reconfig := by simp [Whole.Ev.Reconfig], route_ok := (fun _ h => by cases h), step := hstep
          below_nil := rfl, above_nil := rfl, up_nil := rfl, down_nil := rfl, time_ok := Or.inl ⟨rfl, rfl⟩
          inv := hinv.toNative_of_empty_r4, no_stale := hns, sent4_eq := rfl, errors6_eq := rfl, reasm_eq := rfl }⟩
    · obtain ⟨hsg, hstep⟩ := hr4 rfl; subst hsg
      exact ⟨.completeReasmIcmp4 t k w link .none act [], none,
        { q with paths := st', owed := owed', reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) },
        { not_reconfig := by simp [Whole.Ev.Reconfig], route_ok := (fun _ h => by cases h), step := hstep
          below_nil := rfl, above_nil := rfl, up_nil := rfl, down_nil := rfl, time_ok := Or.inr rfl
          inv := by have hi := hred.inv.toNative_of_empty_r4; simpa only [← post.state_fields] using hi, no_stale := hred.no_stale, sent4_eq := rfl, errors6_eq := rfl, reasm_eq := rfl }⟩⟩

end RoutedArrivalV4Redirect

#print axioms IpNativeRoutedInv.with_reasm_eq
#print axioms native_routed_tick_and_set_now4
#print axioms RoutedArrivalSettlePost.toNative_of_empty_r4
#print axioms native_settle_owed_for_routed_arrival
#print axioms native_v4_deliver_redirect_routed
#print axioms ipNativeEvolvedAt_arrive_v4_redirect_no_noRedir4_of_lt_576
#print axioms native_v4_reassembled_redirect_routed
#print axioms RoutedReassembledRedirectPost.toNative_of_empty_r4

end StackGlue.Poll
