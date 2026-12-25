import StackProofs.Top.Glue.PollEntryIpNativePrepareOwed

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerFrontFitting IpLayerHost IpLayerPmtu
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Arrival checks pending responses at the effective call clock. The host
advances its clock only when the check removes a response. -/
structure NativeArrivalSettlePost
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (host : StackHost R MB) (state : Whole.State) (events : List Whole.Ev) : Prop where
  run : Host.settle_owed (ipMem R MB) s.host now = ok host
  runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) events state
  timed : ∀ ev ∈ events, (Whole.wholeAnyIds4 (hostsOfConfig c c.gateway4 e4 g4 g6 q.six) ipChoices).time ev =
    some (max now.val s.host.now.val)
  ordinary : ∀ ev ∈ events, ¬ ev.Reconfig
  keepsRoutes : state.paths.routes = q.paths.routes
  keepsSix : state.six = q.six
  keepsRedirect : redirOf host = redirOf s.host
  keepsLimit : host.limit = s.host.limit
  inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := host } state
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

/-- Replay settlement from the actual arrival host. The path-limit read uses the
effective clock in both branches. Age is recorded only when settlement advances
the host to that clock by removing pending responses. -/
theorem native_settle_owed_for_arrival
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (normalized : callNow now = now) (aged : q.aged = s.host.now.val) :
    ∃ host state events, NativeArrivalSettlePost c e4 e6 r4 r6 g4 g6 s q now host state events := by
  let eff := core.cmp.impls.OrdU64.max now s.host.now
  have effVal : eff.val = max now.val s.host.now.val := core.cmp.impls.OrdU64.max_val now s.host.now
  have effGe : s.host.now.val ≤ eff.val := by rw [effVal]; exact Nat.le_max_right _ _
  have nowVal : min now.val (U64.max - 1) = now.val := by
    rw [← callNow_val, normalized]
  have effLt : eff.val < U64.max := by
    have orig := inv.nowBelowMax
    omega
  let advanced := { s with host := { s.host with now := eff } }
  have advancedInv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 advanced q := inv.with_now effGe effLt
  obtain ⟨keep4, keep6, qa, age, agedInv, shape⟩ :=
    advancedInv.age_step eff.val (aged ▸ effGe) (le_refl _)
  have sameMax : core.cmp.impls.OrdU64.max now eff = eff := by
    apply UScalar.eq_of_val_eq
    rw [core.cmp.impls.OrdU64.max_val]
    exact Nat.max_eq_right (by rw [effVal]; exact Nat.le_max_left _ _)
  obtain ⟨settled⟩ := ipNativeEvolvedInv_settle_owed now eff.val agedInv (fun _ => by
    change qa.aged = max now.val eff.val
    rw [← core.cmp.impls.OrdU64.max_val, sameMax, shape])
  obtain ⟨head, frontAt⟩ := settled.frontRun
  have readEntries : (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref
      s.host.pmtu6 = ok settled.entries := settled.entries_read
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
    refine ⟨s.host, q, [], {
      run := by rw [effect, same]; simp
      runs := .nil rfl
      timed := by simp
      ordinary := by simp
      keepsRoutes := rfl
      keepsSix := rfl
      keepsRedirect := rfl
      keepsLimit := rfl
      inv := inv
      aged := aged
      clock_ge := le_refl _
      clock_le := Nat.le_max_right _ _
      unchanged := fun _ => ⟨rfl, rfl⟩
      advanced := fun h => absurd rfl h
      dropped := fun h => absurd rfl h
      eventsShape := Or.inl rfl
      left := by simpa only [same] using left }⟩
  · let host := { s.host with icmp := settled.ring, now := eff }
    let events := .age eff.val keep4 keep6 :: settled.drops.map (Whole.Ev.outTooBig eff.val)
    have changed : (settled.ring.len != s.host.icmp.len) = true := by
      have count := settled.settled.len
      have lengthPos := List.length_pos_iff.mpr noDrops
      change settled.ring.len.val + settled.drops.length = s.host.icmp.len.val at count
      simp only [bne_iff_ne, ne_eq]
      intro same
      rw [same] at count
      omega
    obtain ⟨clock, ticked, tick⟩ := host_tick_val (ipMem R MB) { s.host with icmp := settled.ring } now
    have tickVal : clock.val = max s.host.now.val (min now.val (U64.max - 1)) := tick.eff_val
    have tickClock : clock = eff := UScalar.eq_of_val_eq (by rw [tickVal, effVal, nowVal, Nat.max_comm])
    have postClock : settled.clock = eff := UScalar.eq_of_val_eq (by
      rw [settled.now_eq noDrops, nowVal]
      exact (Nat.max_eq_right (by rw [effVal]; exact Nat.le_max_left _ _)).trans rfl)
    have stateEq := settled.settled.stateEq
    have routesEq :=
      congrArg (fun state : Whole.State => state.paths.routes) shape
    have sixEq := congrArg Whole.State.six shape
    have ageEq : qa.aged = eff.val := congrArg Whole.State.aged shape
    have lenEq : settled.ring.len.val + settled.drops.length = s.host.icmp.len.val := settled.settled.len
    have lengthPos := List.length_pos_iff.mpr noDrops
    refine ⟨host, settled.state, events, {
      run := by rw [effect]; simp only [changed, ↓reduceIte]; rw [tick.run, bind_ok, tick.host_eq, tickClock]; rfl
      runs := runs_cons age settled.settled.runs
      timed := ?_
      ordinary := ?_
      keepsRoutes := (congrArg (fun state : Whole.State => state.paths.routes) stateEq).trans routesEq
      keepsSix := (congrArg Whole.State.six stateEq).trans sixEq
      keepsRedirect := rfl
      keepsLimit := rfl
      inv := by simpa only [postClock] using settled.inv
      aged := (congrArg Whole.State.aged stateEq).trans ageEq
      clock_ge := effGe
      clock_le := effVal.le
      unchanged := by simp [events]
      advanced := fun _ => effVal
      dropped := fun _ => by change settled.ring.len.val < s.host.icmp.len.val; omega
      eventsShape := Or.inr ⟨keep4, keep6, settled.drops, noDrops, by dsimp only [events]; rw [← effVal]⟩
      left := left }⟩
    · intro ev mem
      rcases List.mem_cons.mp mem with rfl | drop
      · exact congrArg some effVal
      · obtain ⟨frame, _, rfl⟩ := List.mem_map.mp drop
        exact congrArg some effVal
    · intro ev mem
      rcases List.mem_cons.mp mem with rfl | drop
      · simp [Whole.Ev.Reconfig]
      · obtain ⟨frame, _, rfl⟩ := List.mem_map.mp drop
        simp [Whole.Ev.Reconfig]

#print axioms native_settle_owed_for_arrival

end StackGlue.Poll
