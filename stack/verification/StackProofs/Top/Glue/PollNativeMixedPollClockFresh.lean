import StackProofs.Top.Glue.PollNativeEgressClockFresh
import StackProofs.Top.Glue.PollEntryPrefixLowerReadiness
import StackProofs.Top.Glue.PollNativeRoute6OperativeHeader

/-! Public poll and poll-egress cursor freshness for IPv6 static routes.

Proves that every transport `Host.header_for` call reached during public
`InterfaceOf.poll` and `InterfaceOf.poll_egress` (across ordinary, slow-sync,
and IPv4-acquisition branches, with or without `routes_due` / `Stack.configure`)
executes at the poll clock with `IpLast6FreshAtPollClock` and `LowerStackReady`.
Extracts `Last6Fresh` directly from each reached egress cursor
`NativeHeaderReadSite` to discharge `IpNativeHeaderClause` and
`IpNativeStaticHeaderRouteObligation` without assuming `Last6Fresh` universally
on every `IpNativeEvolvedRel` state.

Note on the remaining higher-level interface seam:
`IpNativeHighMtuLiveRouteObligations` and `IpNativeAdmittedOperations.header`
currently quantify over arbitrary `IpNativeEvolvedRel` states rather than
reached poll-clock egress cursors; the arbitrary-wrap counterexample
`ipNative_wrap4_breaks_last6Fresh_on_clock_advance` is preserved below as the
exact witness that IPv6 route-cache freshness holds at reached egress cursors
rather than on arbitrary clock-advancing wraps. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open StackDriven.Prepare (ipLayer)
open StackEffect.Tx (ipMem)
open Machines

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

/-! ## Section 1: Configuration cache clear and strict `< U64.max` clock bound -/

private theorem host_revalidate_owed6_keeps_last6
    {h h' : StackIpHost R MB} {now : U64}
    (hr : Host.revalidate_owed6 (ipMem R MB) h now = ok h') :
    h'.last6 = h.last6 ∧ h'.last6_until = h.last6_until := by
  unfold Host.revalidate_owed6 at hr
  obtain ⟨_, -, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨⟨_, _, _, _, _, _⟩, -, hr⟩ := Library.bind_ok_inv hr
  cases Library.ok_inj hr; exact ⟨rfl, rfl⟩

/-- `Ip.configure6` unconditionally clears `last6` and sets `last6_until := U64.MAX`. -/
theorem ip_configure6_clears_last6
    {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {addrs : Slice Cidr6} {router6 : U128}
    (hc : Ip.configure6 (ipMem R MB) ip now addrs router6 = ok ip') :
    ip'.host.last6 = (0#u128, 0#u128, none) ∧
    ip'.host.last6_until = core.num.U64.MAX := by
  unfold Ip.configure6 at hc
  obtain ⟨⟨_, _⟩, -, hc⟩ := Library.bind_ok_inv hc; simp only [uncurry_apply_pair] at hc
  unfold Ip.apply6 at hc
  iterate 3 obtain ⟨_, -, hc⟩ := Library.bind_ok_inv hc
  obtain ⟨_, hh3, hc⟩ := Library.bind_ok_inv hc
  obtain ⟨_, -, hc⟩ := Library.bind_ok_inv hc
  cases Library.ok_inj hc
  split at hh3
  · exact host_revalidate_owed6_keeps_last6 hh3
  · cases Library.ok_inj hh3; exact ⟨rfl, rfl⟩

/-- An applied `Stack.configure` unconditionally clears the IPv6 route cache,
immediately establishing both `IpSendLast6Fresh` and `Last6Fresh` alongside
`LowerStackReady` and preserved `last_now`. -/
theorem stack_configure_true_clears_last6
    {st st' : Stack R MB}
    {addrs4 : Std.Array Cidr4 8#usize} {n4 : Usize}
    {addrs6 : Std.Array Cidr6 8#usize} {n6 : Usize}
    {routing : Routing}
    (hCfg : Stack.configure st addrs4 n4 addrs6 n6 routing = ok (true, st'))
    (hReady : LowerStackReady st) :
    LowerStackReady st' ∧
    st'.last_now = st.last_now ∧
    st'.ip.host.last6 = (0#u128, 0#u128, none) ∧
    st'.ip.host.last6_until = core.num.U64.MAX ∧
    IpSendLast6Fresh (liveRoutes6 st'.ip) st'.ip ∧
    Last6Fresh (liveRoutes6 st'.ip) st'.ip := by
  obtain ⟨hReady', hNow'⟩ := stack_configure_keeps_ready hCfg hReady
  have hCleared : st'.ip.host.last6 = (0#u128, 0#u128, none) ∧
      st'.ip.host.last6_until = core.num.U64.MAX := by
    unfold Stack.configure at hCfg
    iterate 4 obtain ⟨_, -, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨b, -, hCfg⟩ := Library.bind_ok_inv hCfg
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hCfg; cases hCfg.1
    | true =>
      simp only [↓reduceIte] at hCfg
      obtain ⟨_, -, hCfg⟩ := Library.bind_ok_inv hCfg
      obtain ⟨⟨_, _, _, _⟩, -, hCfg⟩ := Library.bind_ok_inv hCfg; simp only [uncurry_apply_pair] at hCfg
      iterate 7 obtain ⟨_, -, hCfg⟩ := Library.bind_ok_inv hCfg
      obtain ⟨_, hconf6, hCfg⟩ := Library.bind_ok_inv hCfg
      obtain ⟨st1, hcop, hCfg⟩ := Library.bind_ok_inv hCfg
      obtain ⟨st2, hsync, hCfg⟩ := Library.bind_ok_inv hCfg
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj hCfg
      obtain ⟨_, hcI, _, _, _, _⟩ := copied_preserves_layers hcop
      have hsI : st2.ip = st1.ip := by
        rw [StackEffect.sync_link_due_eq] at hsync
        split at hsync <;> (cases Library.ok_inj hsync; rfl)
      rw [hsI, hcI]; exact ip_configure6_clears_last6 hconf6
  exact ⟨hReady', hNow', hCleared.1, hCleared.2,
    fun _ => Or.inl (by rw [hCleared.1]), fun _ hsome => (hsome (by rw [hCleared.1])).elim⟩

/-- `facade.MAX_INSTANT_MS` is strictly below `U64.max`. -/
theorem max_instant_ms_lt_u64_max : facade.MAX_INSTANT_MS.val < U64.max := by
  simp [facade.MAX_INSTANT_MS, U64.max_eq]

/-- `InterfaceOf.advance_time` preserves `LowerStackReady`, monotonicity of
`last_now`, the strict `< U64.max` clock bound (without requiring any prior
microsecond-to-millisecond alignment), and `last_now ≤ facade.MAX_INSTANT_MS`. -/
theorem advance_time_keeps_ready_and_clock_bound
    {self self' : iface.InterfaceOf R MB} {timestamp eff : time.Instant}
    (hAdv : iface.InterfaceOf.advance_time self timestamp = ok (eff, self'))
    (hReady : LowerStackReady self.stack)
    (clockBound : self.stack.last_now.val < U64.max) :
    LowerStackReady self'.stack ∧
    self.stack.last_now.val ≤ self'.stack.last_now.val ∧
    self'.stack.last_now.val < U64.max ∧
    (self.stack.last_now ≤ facade.MAX_INSTANT_MS →
      self'.stack.last_now ≤ facade.MAX_INSTANT_MS) ∧
    self'.now = eff := by
  obtain ⟨hReady', hMono, hNow⟩ := advance_time_keeps_ready hAdv hReady
  have hBound : self'.stack.last_now.val < U64.max ∧
      (self.stack.last_now ≤ facade.MAX_INSTANT_MS →
        self'.stack.last_now ≤ facade.MAX_INSTANT_MS) := by
    unfold iface.InterfaceOf.advance_time time.Instant.total_micros Stack.impl.last_now
      time.Instant.from_micros at hAdv
    simp only [bind_ok] at hAdv
    by_cases hsame : timestamp.micros = self.now.micros
    · rw [ite_eq_left hsame, ok.injEq, Prod.mk.injEq] at hAdv
      obtain ⟨_, rfl⟩ := hAdv
      exact ⟨clockBound, id⟩
    · rw [ite_eq_right hsame] at hAdv
      obtain ⟨clamped, hclamp, hmsVal, hadv, _⟩ :=
        clamp_micros_spec self.now.micros self.stack.last_now timestamp.micros
      obtain ⟨rawMs, _, hrawVal, hrawMax⟩ := micros_to_ms_spec timestamp.micros
      have hRawLeMax : microsToMsVal timestamp.micros ≤ facade.MAX_INSTANT_MS.val := by
        rw [← hrawVal]; exact hrawMax
      have hRawLtU64 : microsToMsVal timestamp.micros < U64.max :=
        lt_of_le_of_lt hRawLeMax max_instant_ms_lt_u64_max
      rw [hclamp, bind_ok] at hAdv
      obtain ⟨st1, hst1, hAdv⟩ := Library.bind_ok_inv hAdv
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj hAdv
      have hstEq : st1 = { self.stack with last_now := clamped.ms } := by
        cases h : clamped.ms_advanced with
        | false =>
          rw [h, ite_eq_right Bool.false_ne_true, ok.injEq] at hst1
          subst st1
          rw [h] at hadv
          have hnotlt := decide_eq_false_iff_not.mp hadv.symm
          have heq : clamped.ms = self.stack.last_now := UScalar.eq_of_val_eq (by omega)
          rw [heq]
        | true =>
          rw [h, ite_eq_left rfl] at hst1
          obtain ⟨⟨_, st2⟩, hclk, hst1⟩ := Library.bind_ok_inv hst1
          cases Library.ok_inj hst1
          unfold Stack.advance_clock Stack.clamped_now at hclk
          have hnotLt : ¬ (clamped.ms < self.stack.last_now) := by
            show ¬ (clamped.ms.val < self.stack.last_now.val); omega
          rw [ite_eq_right hnotLt, bind_ok, ok.injEq, Prod.mk.injEq] at hclk
          exact hclk.2.symm
      rw [hstEq]
      refine ⟨by dsimp only; omega, fun hLeMax => ?_⟩
      show clamped.ms.val ≤ facade.MAX_INSTANT_MS.val
      have hSelfLe : self.stack.last_now.val ≤ facade.MAX_INSTANT_MS.val := hLeMax
      omega
  exact ⟨hReady', hMono, hBound.1, hBound.2, hNow⟩

/-- Every succeeding `pollBeforeEgress` preserves `LowerStackReady`,
monotonically advances `last_now`, keeps `last_now.val < U64.max`, and keeps
`last_now ≤ facade.MAX_INSTANT_MS` across all three dispatch branches (ordinary,
`sync_sockets_slow`, and IPv4 acquisition) with or without `routes_due`. -/
theorem poll_before_egress_keeps_ready_and_clock_bound
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {timestamp : time.Instant}
    {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
    (hPre : pollBeforeEgress driver tcp udp start timestamp = ok input)
    (hReady : LowerStackReady start.ifaceState.stack)
    (clockBound : start.ifaceState.stack.last_now.val < U64.max) :
    LowerStackReady input.state.ifaceState.stack ∧
    start.ifaceState.stack.last_now.val ≤ input.state.ifaceState.stack.last_now.val ∧
    input.state.ifaceState.stack.last_now.val < U64.max ∧
    (start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS →
      input.state.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS) := by
  have hRxPull : ∀ {isIp : Bool} {st0 : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      {now0 : time.Instant},
      (do
        let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames isIp false
          driver tcp udp st0.ifaceState now0 st0.dev st0.sockets
        let (udpEmpty, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp state sockets
        ok (PollEgressInput.mk ⟨state, dev, sockets⟩ now0 isIp received udpEmpty)) = ok input →
      LowerStackReady st0.ifaceState.stack →
      LowerStackReady input.state.ifaceState.stack ∧
        input.state.ifaceState.stack.last_now = st0.ifaceState.stack.last_now := by
    intro isIp st0 now0 hrun hr0
    obtain ⟨⟨_, s1, _, _⟩, hrx, hrun⟩ := Library.bind_ok_inv hrun
    simp only [uncurry_apply_pair] at hrun
    obtain ⟨⟨_, s2, _⟩, hpull, hrun⟩ := Library.bind_ok_inv hrun
    cases Library.ok_inj hrun
    obtain ⟨hr1, hl1, _⟩ := receive_frames_keeps_ready isIp false driver tcp udp hrx hr0
    obtain ⟨hr2, hl2, _⟩ := pull_phase_keeps_ready tcp udp hpull hr1
    exact ⟨hr2, hl2.trans hl1⟩
  unfold pollBeforeEgress at hPre
  obtain ⟨_, -, hPre⟩ := Library.bind_ok_inv hPre
  obtain ⟨⟨_, s1⟩, hAdv, hPre⟩ := Library.bind_ok_inv hPre
  simp only [uncurry_apply_pair] at hPre
  obtain ⟨hr1, hle1, hbound1, hmax1, _⟩ :=
    advance_time_keeps_ready_and_clock_bound hAdv hReady clockBound
  obtain ⟨s2, hRoutes, hPre⟩ := Library.bind_ok_inv hPre
  have h2 : LowerStackReady s2.stack ∧ s2.stack.last_now = s1.stack.last_now := by
    split at hRoutes
    · obtain ⟨hr2, hl2, _⟩ := routes_due_keeps_ready hRoutes hr1
      exact ⟨hr2, hl2⟩
    · cases Library.ok_inj hRoutes; exact ⟨hr1, rfl⟩
  obtain ⟨_, -, hPre⟩ := Library.bind_ok_inv hPre
  split at hPre
  · obtain ⟨boot, -, hPre⟩ := Library.bind_ok_inv hPre
    cases boot with
    | false =>
      obtain ⟨_, -, hPre⟩ := Library.bind_ok_inv hPre
      obtain ⟨hr3, hl3⟩ := hRxPull hPre h2.1
      have hEq : input.state.ifaceState.stack.last_now = s1.stack.last_now := hl3.trans h2.2
      exact ⟨hr3, by rw [hEq]; exact hle1, by rw [hEq]; exact hbound1,
        fun h => by rw [hEq]; exact hmax1 h⟩
    | true =>
      obtain ⟨⟨_, _⟩, -, hPre⟩ := Library.bind_ok_inv hPre
      simp only [uncurry_apply_pair] at hPre
      obtain ⟨⟨_, s3, _⟩, hpull1, hPre⟩ := Library.bind_ok_inv hPre
      simp only [uncurry_apply_pair] at hPre
      obtain ⟨hr3, hl3, _⟩ := pull_phase_keeps_ready tcp udp hpull1 h2.1
      obtain ⟨⟨_, _⟩, -, hPre⟩ := Library.bind_ok_inv hPre
      simp only [uncurry_apply_pair] at hPre
      obtain ⟨stAcq, hset1, hPre⟩ := Library.bind_ok_inv hPre
      obtain ⟨hr4, hl4⟩ := set_acquiring4_keeps_ready hset1 hr3
      obtain ⟨⟨_, s4, _, _⟩, hrx, hPre⟩ := Library.bind_ok_inv hPre
      simp only [uncurry_apply_pair] at hPre
      obtain ⟨hr5, hl5, _⟩ := receive_frames_keeps_ready false true driver tcp udp hrx hr4
      obtain ⟨stReset, hset2, hPre⟩ := Library.bind_ok_inv hPre
      obtain ⟨hr6, hl6⟩ := set_acquiring4_keeps_ready hset2 hr5
      obtain ⟨⟨_, s5, _⟩, hpull2, hPre⟩ := Library.bind_ok_inv hPre
      simp only [uncurry_apply_pair] at hPre
      obtain ⟨hr7, hl7, _⟩ := pull_phase_keeps_ready tcp udp hpull2 hr6
      obtain ⟨_, -, hPre⟩ := Library.bind_ok_inv hPre
      cases Library.ok_inj hPre
      have hEq : s5.stack.last_now = s1.stack.last_now :=
        hl7.trans (hl6.trans (hl5.trans (hl4.trans (hl3.trans h2.2))))
      exact ⟨hr7, by rw [hEq]; exact hle1, by rw [hEq]; exact hbound1,
        fun h => by rw [hEq]; exact hmax1 h⟩
  · obtain ⟨hr3, hl3⟩ := hRxPull hPre h2.1
    have hEq : input.state.ifaceState.stack.last_now = s1.stack.last_now := hl3.trans h2.2
    exact ⟨hr3, by rw [hEq]; exact hle1, by rw [hEq]; exact hbound1,
      fun h => by rw [hEq]; exact hmax1 h⟩

/-! ## Section 2: Public `InterfaceOf.poll` and `InterfaceOf.poll_egress` cursor freshness -/

/-- Every public `InterfaceOf.poll` call (across all pre-egress and egress
paths, with no prior cache-freshness assumption) reaches a finite list of
native header read sites, each at the poll clock with `IpPollClockReady`
(hence `IpLast6FreshAtPollClock` and `Last6Fresh`), while preserving
`LowerStackReady` and `< U64.max`. -/
theorem public_poll_header_sites_clock_fresh
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (hPoll : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple))
    (hReady : LowerStackReady start.ifaceState.stack)
    (clockBound : start.ifaceState.stack.last_now.val < U64.max) :
    ∃ input, ∃ reads : List (NativeHeaderReadSite R MB),
      pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      (∀ r ∈ reads, r.pollClock = input.state.ifaceState.stack.last_now) ∧
      (∀ r ∈ reads, r.pollClock = out.ifaceState.stack.last_now) ∧
      start.ifaceState.stack.last_now.val ≤ out.ifaceState.stack.last_now.val ∧
      out.ifaceState.stack.last_now.val < U64.max ∧
      (start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS →
        out.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS) ∧
      LowerStackReady out.ifaceState.stack := by
  obtain ⟨input, mid, _, _, hPre, hLoop, _, _, hIface, _⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).mp hPoll
  obtain ⟨hInReady, hMono, hInBound, hInMax⟩ :=
    poll_before_egress_keeps_ready_and_clock_bound driver tcp udp hPre hReady clockBound
  obtain ⟨reads, hReads, hOutClock, hOutReady, hOutBound⟩ :=
    egress_loop_run_header_sites_and_fresh hLoop hInReady hInBound
  rw [hIface] at hOutClock hOutReady hOutBound
  refine ⟨input, reads, hPre, hReads, ?_, ?_, hOutBound, ?_, hOutReady⟩
  · intro r hr; exact (hReads r hr).trans hOutClock.symm
  · rw [hOutClock]; exact hMono
  · intro hLe; rw [hOutClock]; exact hInMax hLe

/-- Helper: `InterfaceOf.ready_egress` records every reached native header read
site at `start.ifaceState.stack.last_now` and preserves `LowerStackReady`,
`last_now`, and `< U64.max`. -/
theorem ready_egress_header_sites_clock_fresh
    (acquiring : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {now : time.Instant} {answer : iface.PollResult}
    (hReadyEg : iface.egress.InterfaceOf.ready_egress acquiring driver tcp udp
      start.ifaceState now start.dev start.sockets = ok (answer, out.toTuple))
    (hReady : LowerStackReady start.ifaceState.stack)
    (clockBound : start.ifaceState.stack.last_now.val < U64.max) :
    ∃ reads : List (NativeHeaderReadSite R MB),
      (∀ r ∈ reads, r.pollClock = start.ifaceState.stack.last_now) ∧
      out.ifaceState.stack.last_now = start.ifaceState.stack.last_now ∧
      LowerStackReady out.ifaceState.stack ∧
      out.ifaceState.stack.last_now.val < U64.max := by
  unfold iface.egress.InterfaceOf.ready_egress at hReadyEg
  obtain ⟨set1, _, hReadyEg⟩ := Library.bind_ok_inv hReadyEg
  obtain ⟨isIp, _, hReadyEg⟩ := Library.bind_ok_inv hReadyEg
  obtain ⟨⟨s1, dev1, set2, _⟩, hLoopBranch, hReadyEg⟩ := Library.bind_ok_inv hReadyEg
  simp only [uncurry_apply_pair] at hReadyEg
  obtain ⟨⟨_, _⟩, _, hReadyEg⟩ := Library.bind_ok_inv hReadyEg
  simp only [uncurry_apply_pair] at hReadyEg
  obtain ⟨_, _, hReadyEg⟩ := Library.bind_ok_inv hReadyEg
  simp only [EgressState.toTuple, ok.injEq, Prod.mk.injEq] at hReadyEg
  obtain ⟨-, hS1, -, -⟩ := hReadyEg
  have hLoop : ∃ (b : Bool) (changed : Bool),
      iface.egress.InterfaceOf.egress_loop b driver tcp udp
        start.ifaceState now start.dev set1 false false = ok (changed, s1, dev1, set2) := by
    cases isIp with
    | true =>
      simp only [↓reduceIte] at hLoopBranch
      obtain ⟨⟨ch, s2, d2, ss2⟩, hL, hLoopBranch⟩ := Library.bind_ok_inv hLoopBranch
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hLoopBranch
      obtain ⟨rfl, rfl, rfl, -⟩ := hLoopBranch
      exact ⟨true, ch, hL⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hLoopBranch
      obtain ⟨⟨ch, s2, d2, ss2⟩, hL, hLoopBranch⟩ := Library.bind_ok_inv hLoopBranch
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hLoopBranch
      obtain ⟨rfl, rfl, rfl, -⟩ := hLoopBranch
      exact ⟨false, ch, hL⟩
  obtain ⟨b, changed, hL⟩ := hLoop
  obtain ⟨reads, hReads, hClock, hLower, hBound⟩ :=
    egress_loop_header_sites_and_fresh
      (start := ⟨start.ifaceState, start.dev, set1⟩) (out := ⟨s1, dev1, set2⟩)
      hL hReady clockBound
  rw [hS1] at hClock hLower hBound
  exact ⟨reads, hReads, hClock, hLower, hBound⟩

/-- Every public `InterfaceOf.poll_egress` call (across ordinary, slow-sync,
and `acquisition_egress` branches, with or without `routes_due`) reaches a
finite list of native header read sites at the poll clock with
`IpPollClockReady`, while preserving `LowerStackReady` and `< U64.max`. -/
theorem public_poll_egress_header_sites_clock_fresh
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (hPollEg : iface.egress.InterfaceOf.poll_egress driver tcp udp start.ifaceState timestamp
      start.dev start.sockets = ok (answer, out.toTuple))
    (hReady : LowerStackReady start.ifaceState.stack)
    (clockBound : start.ifaceState.stack.last_now.val < U64.max) :
    ∃ reads : List (NativeHeaderReadSite R MB),
      (∀ r ∈ reads, r.pollClock = out.ifaceState.stack.last_now) ∧
      start.ifaceState.stack.last_now.val ≤ out.ifaceState.stack.last_now.val ∧
      out.ifaceState.stack.last_now.val < U64.max ∧
      (start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS →
        out.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS) ∧
      LowerStackReady out.ifaceState.stack := by
  unfold iface.egress.InterfaceOf.poll_egress at hPollEg
  obtain ⟨⟨effTs, s1⟩, hAdv, hPollEg⟩ := Library.bind_ok_inv hPollEg
  simp only [uncurry_apply_pair] at hPollEg
  obtain ⟨hr1, hle1, hbound1, hmax1, _⟩ :=
    advance_time_keeps_ready_and_clock_bound hAdv hReady clockBound
  obtain ⟨s2, hRoutes, hPollEg⟩ := Library.bind_ok_inv hPollEg
  have h2 : LowerStackReady s2.stack ∧ s2.stack.last_now = s1.stack.last_now := by
    split at hRoutes
    · obtain ⟨hr2, hl2, _⟩ := routes_due_keeps_ready hRoutes hr1
      exact ⟨hr2, hl2⟩
    · cases Library.ok_inj hRoutes; exact ⟨hr1, rfl⟩
  obtain ⟨_, -, hPollEg⟩ := Library.bind_ok_inv hPollEg
  have hPullReady : ∀ {acquiring : Bool} {sA : iface.InterfaceOf R MB}
      {ssA : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr},
      (do
        let (_, s3, ssB) ← iface.InterfaceOf.pull_phase tcp udp sA ssA
        iface.egress.InterfaceOf.ready_egress acquiring driver tcp udp s3 effTs start.dev ssB) =
        ok (answer, out.toTuple) →
      LowerStackReady sA.stack →
      sA.stack.last_now = s1.stack.last_now →
      ∃ reads : List (NativeHeaderReadSite R MB),
        (∀ r ∈ reads, r.pollClock = out.ifaceState.stack.last_now) ∧
        start.ifaceState.stack.last_now.val ≤ out.ifaceState.stack.last_now.val ∧
        out.ifaceState.stack.last_now.val < U64.max ∧
        (start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS →
          out.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS) ∧
        LowerStackReady out.ifaceState.stack := by
    intro acquiring sA ssA hRun hrA hNowA
    obtain ⟨⟨_, s3, ssB⟩, hPull, hRun⟩ := Library.bind_ok_inv hRun
    simp only [uncurry_apply_pair] at hRun
    obtain ⟨hr3, hNow3, _⟩ := pull_phase_keeps_ready tcp udp hPull hrA
    have hNow3Eq : s3.stack.last_now = s1.stack.last_now := hNow3.trans hNowA
    obtain ⟨reads, hReads, hClockOut, hLowerOut, hBoundOut⟩ :=
      ready_egress_header_sites_clock_fresh acquiring driver tcp udp
        (start := ⟨s3, start.dev, ssB⟩) (out := out) hRun hr3 (by rw [hNow3Eq]; exact hbound1)
    have hOutEq : out.ifaceState.stack.last_now = s1.stack.last_now := hClockOut.trans hNow3Eq
    refine ⟨reads, fun r hr => (hReads r hr).trans hClockOut.symm,
      by rw [hOutEq]; exact hle1, hBoundOut,
      fun h => by rw [hOutEq]; exact hmax1 h, hLowerOut⟩
  split at hPollEg
  · obtain ⟨boot, -, hPollEg⟩ := Library.bind_ok_inv hPollEg
    cases boot with
    | true =>
      simp only [↓reduceIte] at hPollEg
      unfold iface.egress.InterfaceOf.acquisition_egress at hPollEg
      obtain ⟨⟨_, ss1⟩, _, hPollEg⟩ := Library.bind_ok_inv hPollEg
      simp only [uncurry_apply_pair] at hPollEg
      exact hPullReady hPollEg h2.1 h2.2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hPollEg
      obtain ⟨ss1, _, hPollEg⟩ := Library.bind_ok_inv hPollEg
      exact hPullReady hPollEg h2.1 h2.2
  · exact hPullReady hPollEg h2.1 h2.2

/-! ## Section 3: Call-site routed header bridge, unmodified projections, and counterexample -/

/-- Extract `Last6Fresh` from the reached cursor supplies the IPv6 header clause
for device MTUs across `68..65535` with arbitrary route tables. -/
theorem nativeHeaderReadSite_v6_header_clause
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {site : NativeHeaderReadSite R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {da : Array U8 16#usize}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 site.stack.ip l h st)
    (clean6 : IpNativeStaticRoutes6Clean r6 st.q.paths)
    (destination : site.request.destination = .V6 da) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor site.stack.ip l h site.request :=
  ipNativeEvolvedAt_header_v6_of_clean atSt clean6
    (by rw [← atSt.inv.routes6Take]; exact site.last6Fresh) destination

/-- Extract `Last6Fresh` directly from a reached egress cursor `site` to
discharge the complete `IpNativeStaticHeaderRouteObligation` (both `routedV4`
and `routedV6`) from `(v4Clean, v6Clean)` alone, with zero `Last6Fresh`
hypothesis. -/
theorem nativeHeaderReadSite_static_header_obligation
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {site : NativeHeaderReadSite R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (v4Clean : ∀ c e4 e6 r4 r6 st,
      IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6
        site.stack.ip l h st →
      IpNativeStaticRoutes4Clean e4 r4 site.stack.ip st.q.paths)
    (v6Clean : ∀ c e4 e6 r4 r6 st,
      IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6
        site.stack.ip l h st →
      IpNativeStaticRoutes6Clean r6 st.q.paths) :
    IpNativeStaticHeaderRouteObligation c₀ e4₀ g4 g6 six₀ ctor site.stack.ip l h site.request :=
  ipNativeStaticHeaderRouteObligation_of_clean v4Clean v6Clean (fun _ => site.last6Fresh)

/-- Direct mixed-poll bridge: every reached `NativeHeaderReadSite` produced by
`public_poll_header_sites_clock_fresh` immediately discharges its routed
`IpNativeStaticHeaderRouteObligation` on any `IpNativeEvolvedAt` witness at
that read site, with freshness extracted directly from the egress cursor. -/
theorem public_poll_header_sites_routed_obligations
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (hPoll : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple))
    (hReady : LowerStackReady start.ifaceState.stack)
    (clockBound : start.ifaceState.stack.last_now.val < U64.max) :
    ∃ input, ∃ reads : List (NativeHeaderReadSite R MB),
      pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      (∀ r ∈ reads, r.pollClock = out.ifaceState.stack.last_now) ∧
      (∀ r ∈ reads, ∀ {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
        {six₀ : Whole.Six} {ctor : Whole.State → Prop} {l : List IpEvolvedEv} {h : List IpEv},
        (∀ c e4 e6 r4 r6 st,
          IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6
            r.stack.ip l h st →
          IpNativeStaticRoutes4Clean e4 r4 r.stack.ip st.q.paths) →
        (∀ c e4 e6 r4 r6 st,
          IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6
            r.stack.ip l h st →
          IpNativeStaticRoutes6Clean r6 st.q.paths) →
        IpNativeStaticHeaderRouteObligation c₀ e4₀ g4 g6 six₀ ctor r.stack.ip l h r.request) ∧
      LowerStackReady out.ifaceState.stack ∧
      out.ifaceState.stack.last_now.val < U64.max := by
  obtain ⟨input, reads, hPre, _, hClockOut, _, hBoundOut, _, hReadyOut⟩ :=
    public_poll_header_sites_clock_fresh driver tcp udp hPoll hReady clockBound
  exact ⟨input, reads, hPre, hClockOut,
    fun r _ _ _ _ _ _ _ _ _ v4Clean v6Clean =>
      nativeHeaderReadSite_static_header_obligation v4Clean v6Clean,
    hReadyOut, hBoundOut⟩

/-- Unmodified empty-route IPv6 header projection (`liveRoutes6 s = []`). -/
theorem ipNativeEvolvedRel_header_v6_empty_routes_projection
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (empty6 : liveRoutes6 s = [])
    (destination : rq.destination = .V6 da) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq :=
  ipNativeEvolvedRel_header_v6_of_empty_r6 rel empty6 destination

/-- Unmodified established fresh-state IPv6 header projection. -/
theorem ipNativeEvolvedAt_header_v6_established_fresh_projection
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (clean6 : IpNativeStaticRoutes6Clean r6 st.q.paths)
    (hFresh : Last6Fresh r6 s)
    (destination : rq.destination = .V6 da) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq :=
  ipNativeEvolvedAt_header_v6_of_clean atSt clean6 hFresh destination

/-- Preserved arbitrary-wrap counterexample showing why `Last6Fresh` is an
egress call-site cursor property rather than an invariant of arbitrary
clock-advancing `Ip.wrap` transitions. -/
theorem ipNative_wrap4_breaks_last6Fresh_counterexample
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {sa da : Array U8 4#usize} {now : U64} {out out' : Slice U8}
    {src6 dst6 nh6 : U128}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (nonempty6 : r6 ≠ [])
    (cached6 : s.host.last6 = (src6, dst6, some nh6))
    (freshBefore : s.host.now.val < s.host.last6_until.val)
    (pastDeadline : s.host.last6_until.val ≤ callTime now)
    (entries : Slice PathMtu4) (cache : IpLayerPmtu.Pmtu4View (ipMem R MB) s.host entries)
    (floorHeld : Bool)
    (hfloor : floorHeld = IpLayerPmtu.floorHeld4 entries s.host.path_mtu_entries.1.val
      (core.num.U32.from_be_bytes da) (if callNow now > s.host.now then callNow now else s.host.now)
      s.host.config.path_mtu_expiry_ms.1)
    (hsrc_eq : rq.source = .V4 sa) (hdst_eq : rq.destination = .V4 da)
    (hsrc_ok : ((core.num.U32.from_be_bytes sa).val / 2 ^ 24 = 0 ∧ rq.initializing = true ∧
        rq.protocol.val = 17 ∧ (core.num.U32.from_be_bytes sa).val = 0 ∧
        (core.num.U32.from_be_bytes da).val = 4294967295) ∨
      ((core.num.U32.from_be_bytes sa).val / 2 ^ 24 ≠ 0 ∧
        e4.any (fun e => e.address == core.num.U32.from_be_bytes sa) = true))
    (id : U16) (after : id4.Identifications)
    (hAllocation :
      let eff := if callNow now > s.host.now then callNow now else s.host.now
      let tuple : id4.Tuple := ⟨core.num.U32.from_be_bytes sa, core.num.U32.from_be_bytes da, rq.protocol⟩
      if (sendOf rq []).df4 floorHeld then id = 0#u16 ∧ after = s.host.ident4
      else ∃ (lifetime : U64) (issued : Nat),
        Host.identification_lifetime (ipMem R MB) s.host = ok lifetime ∧
        lifetime.val = max 120000 (max 1 c.reassembly_timeout_ms.val) ∧
        id4.Identifications.take s.host.ident4 tuple eff lifetime = ok (some id, after) ∧
        IpLayerId4.Issue s.host.ident4 after tuple eff lifetime id issued)
    (hw : fictionet_proto_ip.ipv4.write out
        { tos := rq.tos, identification := id,
          dont_fragment := (sendOf rq []).df4 floorHeld, ttl := rq.hop_limit.getD c.hop_limit,
          protocol := rq.protocol, source := core.num.U32.from_be_bytes sa,
          destination := core.num.U32.from_be_bytes da } = ok (true, out')) :
    Last6Fresh r6 s ∧
      ∃ s', (ipLayer R MB).wrap s now rq out = ok (s', out') ∧ ¬ Last6Fresh r6 s' :=
  ipNative_wrap4_breaks_last6Fresh_on_clock_advance hinv nonempty6 cached6 freshBefore
    pastDeadline entries cache floorHeld hfloor hsrc_eq hdst_eq hsrc_ok id after hAllocation hw

#print axioms ip_configure6_clears_last6
#print axioms stack_configure_true_clears_last6
#print axioms max_instant_ms_lt_u64_max
#print axioms advance_time_keeps_ready_and_clock_bound
#print axioms poll_before_egress_keeps_ready_and_clock_bound
#print axioms public_poll_header_sites_clock_fresh
#print axioms ready_egress_header_sites_clock_fresh
#print axioms public_poll_egress_header_sites_clock_fresh
#print axioms nativeHeaderReadSite_v6_header_clause
#print axioms nativeHeaderReadSite_static_header_obligation
#print axioms public_poll_header_sites_routed_obligations
#print axioms ipNativeEvolvedRel_header_v6_empty_routes_projection
#print axioms ipNativeEvolvedAt_header_v6_established_fresh_projection
#print axioms ipNative_wrap4_breaks_last6Fresh_counterexample

end StackGlue.Poll
