import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollUdpRetainedMixedComplete
import StackProofs.Top.Glue.PollPublicMixedLifecycle

/-! Non-bootstrap `InterfaceOf.poll` slow-sync factorization and `UdpSocketTableInv`
preservation across every phase of `InterfaceOf.poll`:
1. Proves `egressLoopRun_pollFrame` and `poll_maintenance_now_pollFrame` so
   `UdpSocketTableInv` holds before Location 2 slow sync as well as after
   `EgressLoopRun` and `finish_egress_poll`.
2. Factors `pollBeforeEgress` explicitly across BOTH native slow-sync locations:
   Location 1 (pre-ingress generation mismatch) and Location 2 (post-ingress
   `pull_phase` after `poll_maintenance_now`), retaining exact `RxDeviceTrace`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section EgressAndPollFactorization

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem egressRound_pollFrame {isIp udpEmpty tcpIdle : Bool} {now : time.Instant}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s : State} {changed : Bool} {adv : EgressAdvance State}
    (hRead : ∃ n, (udpRowsOf udp).count s.sockets.udp.udp.rows = ok n)
    (hRound : egressRound isIp udpEmpty tcpIdle driver now tcp udp s changed = ok adv) :
    match adv with
    | .next out _ => UdpSocketsPollFrame udp s.sockets.udp out.sockets.udp
    | .stop out _ _ => UdpSocketsPollFrame udp s.sockets.udp out.sockets.udp := by
  unfold egressRound egressRoundBody at hRound
  obtain ⟨tick, _, hRound⟩ := Library.bind_ok_inv hRound
  obtain ⟨due, _, hRound⟩ := Library.bind_ok_inv hRound
  obtain ⟨⟨udpState, waits⟩, hU, hRound⟩ := Library.bind_ok_inv hRound
  simp only [Std.uncurry_apply_pair] at hRound
  have hUdpEq : udpState = s.sockets.udp := by
    cases udpEmpty with
    | true => cases (Prod.mk.inj (Library.ok_inj hU)).1; rfl
    | false =>
      obtain ⟨_, _, hU⟩ := Library.bind_ok_inv hU
      cases (Prod.mk.inj (Library.ok_inj hU)).1; rfl
  subst hUdpEq
  cases hCond : (due || waits) with
  | false =>
    simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hRound
    cases Library.ok_inj hRound; exact .refl _
  | true =>
    simp only [hCond, ↓reduceIte] at hRound
    obtain ⟨⟨went, ifaceS, dev1, sock1, marked⟩, hTurn, hRound⟩ := Library.bind_ok_inv hRound
    simp only [Std.uncurry_apply_pair] at hRound
    have hFr1 : UdpSocketsPollFrame udp s.sockets.udp sock1.udp :=
      turn_pollFrame udpRows (set := { s.sockets with tcp := { s.sockets.tcp with now := tick } }) hRead hTurn
    cases went with
    | Sent | Nothing | Full =>
      cases Library.ok_inj hRound; exact hFr1
    | Retry =>
      obtain ⟨⟨low, st1, dev2⟩, _, hRound⟩ := Library.bind_ok_inv hRound
      simp only [Std.uncurry_apply_pair] at hRound
      cases low with
      | Retry | Nothing | Full =>
        cases Library.ok_inj hRound; exact hFr1
      | Sent =>
        obtain ⟨⟨cont, _, _, _⟩, _, hRound⟩ := Library.bind_ok_inv hRound
        simp only [Std.uncurry_apply_pair] at hRound
        cases cont with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hRound
          cases Library.ok_inj hRound; exact hFr1
        | true =>
          simp only [↓reduceIte] at hRound
          obtain ⟨tcpFirst, _, hRound⟩ := Library.bind_ok_inv hRound
          cases tcpFirst with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hRound
            cases Library.ok_inj hRound; exact hFr1
          | true =>
            simp only [↓reduceIte] at hRound
            obtain ⟨_, _, hRound⟩ := Library.bind_ok_inv hRound
            obtain ⟨us, hPull, hRound⟩ := Library.bind_ok_inv hRound
            cases Library.ok_inj hRound
            obtain ⟨n, hCnt⟩ := hRead
            exact hFr1.trans (udp_pull_all_pollFrame udpRows entries ⟨n, hFr1.2.2.2.1.trans hCnt⟩ hPull)

private theorem untilRun_pollFrame {isIp udpEmpty tcpIdle : Bool} {now : time.Instant}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s out : State} {before changed resume : Bool}
    (hRun : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) s before out changed resume)
    (hRead : ∃ n, (udpRowsOf udp).count s.sockets.udp.udp.rows = ok n) :
    UdpSocketsPollFrame udp s.sockets.udp out.sockets.udp := by
  induction hRun with
  | stop done => exact egressRound_pollFrame udpRows entries hRead done
  | next adv _ ih =>
    have h1 := egressRound_pollFrame udpRows entries hRead adv
    obtain ⟨n, hCnt⟩ := hRead
    exact h1.trans (ih ⟨n, h1.2.2.2.1.trans hCnt⟩)

private theorem untilBlockedRun_pollFrame {isIp udpEmpty tcpIdle : Bool} {now : time.Instant}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s out : State} {before changed resume : Bool}
    (hRead : ∃ n, (udpRowsOf udp).count s.sockets.udp.udp.rows = ok n)
    (hRun : UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle s before out changed resume) :
    UdpSocketsPollFrame udp s.sockets.udp out.sockets.udp := by
  cases hRun with
  | full _ => exact .refl _
  | ready _ turns =>
    have h := untilRun_pollFrame udpRows entries turns hRead
    exact h

private theorem pullAfterRetry_pollFrame
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s : State} {ready : Socks}
    (hRead : ∃ n, (udpRowsOf udp).count s.sockets.udp.udp.rows = ok n)
    (hPull : pullAfterRetry udp s = ok ready) :
    UdpSocketsPollFrame udp s.sockets.udp ready.udp := by
  unfold pullAfterRetry at hPull
  obtain ⟨b, _, hPull⟩ := Library.bind_ok_inv hPull
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hPull
    cases Library.ok_inj hPull; exact .refl _
  | true =>
    simp only [↓reduceIte] at hPull
    obtain ⟨_, _, hPull⟩ := Library.bind_ok_inv hPull
    obtain ⟨us, hAll, hPull⟩ := Library.bind_ok_inv hPull
    cases Library.ok_inj hPull
    exact udp_pull_all_pollFrame udpRows entries hRead hAll

private theorem resumeRun_pollFrame {isIp udpEmpty tcpIdle : Bool} {now : time.Instant}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s out : State}
    (hRead : ∃ n, (udpRowsOf udp).count s.sockets.udp.udp.rows = ok n)
    (hRun : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle s out) :
    UdpSocketsPollFrame udp s.sockets.udp out.sockets.udp := by
  induction hRun with
  | @stop start finish ready changed pulled phase =>
    have h1 := pullAfterRetry_pollFrame udpRows entries hRead pulled
    obtain ⟨n, hCnt⟩ := hRead
    exact h1.trans (untilBlockedRun_pollFrame udpRows entries (s := { start with sockets := ready })
      ⟨n, h1.2.2.2.1.trans hCnt⟩ (egress_phase_to_run (start := { start with sockets := ready }) phase))
  | @again start mid finish ready changed pulled phase _ ih =>
    have h1 := pullAfterRetry_pollFrame udpRows entries hRead pulled
    obtain ⟨n, hCnt⟩ := hRead
    have h2 := untilBlockedRun_pollFrame udpRows entries (s := { start with sockets := ready })
      ⟨n, h1.2.2.2.1.trans hCnt⟩ (egress_phase_to_run (start := { start with sockets := ready }) phase)
    exact (h1.trans h2).trans (ih ⟨n, h2.2.2.2.1.trans (h1.2.2.2.1.trans hCnt)⟩)

/-- Every `EgressLoopRun` preserves `UdpSocketsPollFrame` (and therefore
`UdpSocketTableInv`) unconditionally across all turns, retries, and pulls. -/
theorem egressLoopRun_pollFrame {isIp udpEmpty : Bool} {now : time.Instant}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s out : State} {before changed : Bool}
    (hRead : ∃ n, (udpRowsOf udp).count s.sockets.udp.udp.rows = ok n)
    (hRun : EgressLoopRun driver now tcp udp isIp udpEmpty s out before changed) :
    UdpSocketsPollFrame udp s.sockets.udp out.sockets.udp := by
  obtain ⟨tcpIdle, mid, resume, _, hPhase, hRes⟩ := hRun
  have h1 := untilBlockedRun_pollFrame udpRows entries hRead hPhase
  cases resume with
  | false => rw [hRes]; exact h1
  | true =>
    obtain ⟨n, hCnt⟩ := hRead
    exact h1.trans (resumeRun_pollFrame udpRows entries ⟨n, h1.2.2.2.1.trans hCnt⟩ hRes)

/-- `Stack.poll_maintenance_now` preserves `UdpSocketsPollFrame` (and therefore
`UdpSocketTableInv`) right up to Location 2 (`pull_phase` slow sync). -/
theorem poll_maintenance_now_pollFrame
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {st st' : Stack R MB} {ss ss' : Socks} {changed : Bool}
    (hRead : ∃ n, (udpRowsOf udp).count ss.udp.udp.rows = ok n)
    (maintained : Stack.poll_maintenance_now (socketUpper tcp udp) st ss = ok (changed, st', ss')) :
    UdpSocketsPollFrame udp ss.udp ss'.udp := by
  have mEq := maintained
  rw [poll_maintenance_now_eq] at mEq
  obtain ⟨⟨low0, m1⟩, hbr, mEq⟩ := Library.bind_ok_inv mEq
  obtain ⟨m2, hpull, mEq⟩ := Library.bind_ok_inv mEq
  obtain ⟨⟨_, _⟩, _, mEq⟩ := Library.bind_ok_inv mEq
  simp only [Std.uncurry_apply_pair] at mEq
  have eq := Library.ok_inj mEq; simp only [Prod.mk.injEq] at eq; obtain ⟨_, _, rfl⟩ := eq
  have hDrainFr : ∀ {start ip out tick} {b : Socks},
      (∃ n, (udpRowsOf udp).count b.udp.udp.rows = ok n) →
      StackEffect.DrainRun (R := R) (MB := MB) (socketUpper tcp udp) tick start ip b out →
      UdpSocketsPollFrame udp b.udp out.2.2.udp := by
    intro start ip out tick b hRb hd
    induction hd with
    | stop => exact .refl _
    | taken _ told _ ih =>
      have h1 := socket_unblocked_pollFrame udpRows hRb told
      obtain ⟨n, hn⟩ := hRb
      exact h1.trans (ih ⟨n, h1.2.2.2.1.trans hn⟩)
    | @up _ _ _ _ _ _ _ _ _ failure _ _ _ _ handed told _ ih =>
      have h1 := match failure, handed with
        | none, h => by cases Library.ok_inj h; exact UdpSocketsPollFrame.refl _
        | some _, h => socket_failed_v6_pollFrame udpRows entries hRb h
      obtain ⟨n, hn⟩ := hRb
      have h2 := socket_unblocked_pollFrame udpRows ⟨n, h1.2.2.2.1.trans hn⟩ told
      exact (h1.trans h2).trans (ih ⟨n, h2.2.2.2.1.trans (h1.2.2.2.1.trans hn)⟩)
  have hm1 : UdpSocketsPollFrame udp ss.udp m1.udp := by
    split at hbr
    · unfold Stack.drain_link_up at hbr
      obtain ⟨⟨l, i, last⟩, hd, hbr⟩ := Library.bind_ok_inv hbr
      obtain ⟨_, _, hbr⟩ := Library.bind_ok_inv hbr
      cases (Library.ok_pair_inj hbr).2
      exact hDrainFr hRead
        ((StackEffect.drain_link_up_loop_iff (socketUpper tcp udp) st.link st.ip ss st.last_now (l, i, m1)).1 hd)
    · cases (Library.ok_pair_inj hbr).2; exact .refl _
  obtain ⟨n, hn⟩ := hRead
  unfold sockets.upper.SocketSet.pull_transports at hpull
  obtain ⟨_, _, hpull⟩ := Library.bind_ok_inv hpull
  obtain ⟨_, _, hpull⟩ := Library.bind_ok_inv hpull
  obtain ⟨q, -, hpull⟩ := Library.bind_ok_inv hpull
  cases q with
  | true => cases Library.ok_inj hpull; exact hm1
  | false =>
    obtain ⟨_, hpall, hpull⟩ := Library.bind_ok_inv hpull
    cases Library.ok_inj hpull
    exact hm1.trans (udp_pull_all_pollFrame udpRows entries ⟨n, hm1.2.2.2.1.trans hn⟩ hpall)

/-- Exact factorization of BOTH slow-sync locations in a non-bootstrap
`InterfaceOf.poll` prefix (`pollBeforeEgress`):
- Location 1 (pre-ingress slow sync): `cfg.stack.config_gen ≠ start.sockets.config_gen`
  and `InterfaceOf.sync_sockets_slow tcp udp cfg start.sockets = ok preSynced`,
  or `cfg.stack.config_gen = start.sockets.config_gen` with `preSynced = start.sockets`;
- Ingress frames: `receive_frames` with exact `RxDeviceTrace`;
- Maintenance: `poll_maintenance_now = ok (maintChanged, maintStack, maintSocks)`;
- Location 2 (post-ingress `pull_phase` slow sync): either no post-ingress sync
  (`input.state.sockets = maintSocks`) or `maintChanged = true`,
  `needs_config_sync = ok true`, and
  `InterfaceOf.sync_sockets_slow tcp udp { rxIface with stack := maintStack } maintSocks = ok input.state.sockets`. -/
structure PollBothSlowSyncLocations
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (start : State) (timestamp : time.Instant) (input : Input) : Type where
  timed : iface.InterfaceOf R MB
  cfg : iface.InterfaceOf R MB
  preSynced : Socks
  prePullEmpty : Bool
  prePullIface : iface.InterfaceOf R MB
  prePullSocks : Socks
  rxIface : iface.InterfaceOf R MB
  rxSocks : Socks
  rxFrames : List (Slice U8)
  maintChanged : Bool
  maintStack : Stack R MB
  maintSocks : Socks
  mediumEq : Stack.is_ip_medium start.ifaceState.stack = ok input.isIp
  cfgMedium : cfg.stack.link.medium = start.ifaceState.stack.link.medium
  prePullMedium : prePullIface.stack.link.medium = cfg.stack.link.medium
  advanced : iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (input.now, timed)
  routed : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg
  location1 :
    (start.sockets.config_gen = cfg.stack.config_gen ∧ preSynced = clockedSockets start.sockets timed.stack.last_now) ∨
    (start.sockets.config_gen ≠ cfg.stack.config_gen ∧
      sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp start.sockets = ok false ∧
      iface.InterfaceOf.sync_sockets_slow tcp udp cfg (clockedSockets start.sockets timed.stack.last_now) = ok preSynced)
  prePulled : iface.InterfaceOf.pull_phase tcp udp cfg preSynced =
    ok (prePullEmpty, prePullIface, prePullSocks)
  received : iface.ingress.InterfaceOf.receive_frames input.isIp false driver tcp udp
    prePullIface input.now start.dev prePullSocks = ok (input.received, rxIface, input.state.dev, rxSocks)
  rxTrace : RxDeviceTrace driver input.now start.dev rxFrames input.state.dev
  rxFlag : input.received = !rxFrames.isEmpty
  pulled : iface.InterfaceOf.pull_phase tcp udp rxIface rxSocks =
    ok (input.udpEmpty, input.state.ifaceState, input.state.sockets)
  maintained : Stack.poll_maintenance_now (socketUpper tcp udp) rxIface.stack rxSocks =
    ok (maintChanged, maintStack, maintSocks)
  ifaceAtEgress : input.state.ifaceState = { rxIface with stack := maintStack }
  location2 :
    ((maintChanged = false ∨
        facade.needs_config_sync maintSocks.config_gen maintStack.config_gen = ok false) ∧
      input.state.sockets = maintSocks) ∨
    (maintChanged = true ∧
      facade.needs_config_sync maintSocks.config_gen maintStack.config_gen = ok true ∧
      iface.InterfaceOf.sync_sockets_slow tcp udp { rxIface with stack := maintStack } maintSocks =
        ok input.state.sockets)

private theorem routes_due_keeps_medium_local {R MB : Usize}
    {s s' : iface.InterfaceOf R MB} (run : iface.InterfaceOf.routes_due s = ok s') :
    s'.stack.link.medium = s.stack.link.medium := by
  unfold iface.InterfaceOf.routes_due at run
  obtain ⟨⟨applied, st'⟩, hcfg, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  cases applied with
  | false => rw [stack_configure_native_refused hcfg]
  | true => exact (stack_configure_factor hcfg).2.1.1

/-- Factor any non-bootstrap `pollBeforeEgress` into its exact Location 1
(pre-ingress) and Location 2 (post-ingress `pull_phase`) slow-sync trace. -/
theorem pollBeforeEgress_factor_both_slow_sync_locations
    {start : State} {timestamp : time.Instant} {input : Input}
    (hNoBoot : ∀ (timed cfg : iface.InterfaceOf R MB) (now : time.Instant),
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (now, timed) →
      (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg →
      start.sockets.config_gen ≠ cfg.stack.config_gen →
      sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp start.sockets = ok false)
    (hPrep : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    Nonempty (PollBothSlowSyncLocations driver tcp udp start timestamp input) := by
  have hUnfold := hPrep
  unfold pollBeforeEgress at hUnfold
  obtain ⟨isIp, hMed, hUnfold⟩ := Library.bind_ok_inv hUnfold
  obtain ⟨⟨now, timed, ss1⟩, hClocks, hUnfold⟩ := Library.bind_ok_inv hUnfold
  obtain ⟨hAdv, hss1⟩ := advance_clocks_inv hClocks
  subst hss1
  simp only [Std.uncurry_apply_pair] at hUnfold
  obtain ⟨cfg, hCfg, hUnfold⟩ := Library.bind_ok_inv hUnfold
  have hMed1 : timed.stack.link.medium = start.ifaceState.stack.link.medium := by
    unfold iface.InterfaceOf.advance_time at hAdv
    obtain ⟨_, _, hAdv⟩ := Library.bind_ok_inv hAdv
    obtain ⟨_, _, hAdv⟩ := Library.bind_ok_inv hAdv
    split at hAdv
    · cases (Prod.mk.inj (Library.ok_inj hAdv)).2; rfl
    · obtain ⟨_, _, hAdv⟩ := Library.bind_ok_inv hAdv
      obtain ⟨clamped, _, hAdv⟩ := Library.bind_ok_inv hAdv
      obtain ⟨sClk, hClk, hAdv⟩ := Library.bind_ok_inv hAdv
      obtain ⟨_, _, hAdv⟩ := Library.bind_ok_inv hAdv
      cases (Prod.mk.inj (Library.ok_inj hAdv)).2
      split at hClk
      · obtain ⟨⟨_, s1⟩, hAc, hClk⟩ := Library.bind_ok_inv hClk
        cases Library.ok_inj hClk
        unfold Stack.advance_clock at hAc
        obtain ⟨_, _, hAc⟩ := Library.bind_ok_inv hAc
        cases (Prod.mk.inj (Library.ok_inj hAc)).2; rfl
      · cases Library.ok_inj hClk; rfl
  have hCfgMed : cfg.stack.link.medium = start.ifaceState.stack.link.medium := by
    cases hC : timed.changed with
    | false => simp only [hC, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hCfg; rw [← hCfg, hMed1]
    | true => simp only [hC, ↓reduceIte] at hCfg; exact (routes_due_keeps_medium_local hCfg).trans hMed1
  obtain ⟨gen, hGen, hUnfold⟩ := Library.bind_ok_inv hUnfold
  have hGenEq : gen = cfg.stack.config_gen := (Library.ok_inj hGen).symm
  subst hGenEq
  have finishRxPull : ∀ (preSynced : Socks),
      ((start.sockets.config_gen = cfg.stack.config_gen ∧ preSynced = clockedSockets start.sockets timed.stack.last_now) ∨
       (start.sockets.config_gen ≠ cfg.stack.config_gen ∧
         sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp start.sockets = ok false ∧
         iface.InterfaceOf.sync_sockets_slow tcp udp cfg (clockedSockets start.sockets timed.stack.last_now) = ok preSynced)) →
      (do
        let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp cfg preSynced
        let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames isIp false driver tcp udp
          state now start.dev sockets
        let (udpEmpty, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp state sockets
        ok ⟨⟨state, dev, sockets⟩, now, isIp, received, udpEmpty⟩ : Result Input) = ok input →
      Nonempty (PollBothSlowSyncLocations driver tcp udp start timestamp input) := by
    intro preSynced hLoc1 hRP
    obtain ⟨⟨prePullEmpty, prePullIface, prePullSocks⟩, hPrePull, hRP⟩ := Library.bind_ok_inv hRP
    simp only [Std.uncurry_apply_pair] at hRP
    have hPrePullMed : prePullIface.stack.link.medium = cfg.stack.link.medium :=
      pull_phase_keeps_medium tcp udp hPrePull
    obtain ⟨⟨received, rxIface, rxDev, rxSocks⟩, hRx, hRP⟩ := Library.bind_ok_inv hRP
    simp only [Std.uncurry_apply_pair] at hRP
    obtain ⟨⟨udpEmpty, pullIface, pullSocks⟩, hPull, hRP⟩ := Library.bind_ok_inv hRP
    simp only [Std.uncurry_apply_pair] at hRP
    have hInEq : (⟨⟨pullIface, rxDev, pullSocks⟩, now, isIp, received, udpEmpty⟩ : Input) = input :=
      Library.ok_inj hRP
    subst hInEq
    have hRun := (receive_frames_loop_iff isIp false driver tcp udp now prePullIface start.dev prePullSocks false
      (received, rxIface, rxDev, rxSocks)).1 hRx
    obtain ⟨rxFrames, hRxTrace, hRxFlag⟩ := receive_loop_run_rx_trace hRun
    have hRxFlag' : received = !rxFrames.isEmpty := by simpa only [Bool.false_or] using hRxFlag
    have hPullOrig := hPull
    have hPullU := hPull
    unfold iface.InterfaceOf.pull_phase at hPullU
    obtain ⟨⟨maintChanged, maintStack, maintSocks⟩, hMaint, hPullU⟩ := Library.bind_ok_inv hPullU
    simp only [Std.uncurry_apply_pair] at hPullU
    rw [pull_phase_eq tcp udp rxIface rxSocks hMaint] at hPull
    cases maintChanged with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hPull
      obtain ⟨_, hIfaceEq, hSockEq⟩ := hPull
      exact ⟨⟨timed, cfg, preSynced, prePullEmpty, prePullIface, prePullSocks,
        rxIface, rxSocks, rxFrames, false, maintStack, maintSocks,
        hMed, hCfgMed, hPrePullMed, hAdv, hCfg, hLoc1, hPrePull, hRx, hRxTrace, hRxFlag',
        hPullOrig, hMaint, hIfaceEq.symm, Or.inl ⟨Or.inl rfl, hSockEq.symm⟩⟩⟩
    | true =>
      simp only [↓reduceIte] at hPull
      obtain ⟨needs, hNeeds, hPull⟩ := Library.bind_ok_inv hPull
      cases needs with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hPull
        obtain ⟨_, hIfaceEq, hSockEq⟩ := hPull
        exact ⟨⟨timed, cfg, preSynced, prePullEmpty, prePullIface, prePullSocks,
          rxIface, rxSocks, rxFrames, true, maintStack, maintSocks,
          hMed, hCfgMed, hPrePullMed, hAdv, hCfg, hLoc1, hPrePull, hRx, hRxTrace, hRxFlag',
          hPullOrig, hMaint, hIfaceEq.symm, Or.inl ⟨Or.inr hNeeds, hSockEq.symm⟩⟩⟩
      | true =>
        simp only [↓reduceIte] at hPull
        obtain ⟨synced2, hSync2, hPull⟩ := Library.bind_ok_inv hPull
        simp only [ok.injEq, Prod.mk.injEq] at hPull
        obtain ⟨_, hIfaceEq, hSockEq⟩ := hPull
        exact ⟨⟨timed, cfg, preSynced, prePullEmpty, prePullIface, prePullSocks,
          rxIface, rxSocks, rxFrames, true, maintStack, maintSocks,
          hMed, hCfgMed, hPrePullMed, hAdv, hCfg, hLoc1, hPrePull, hRx, hRxTrace, hRxFlag',
          hPullOrig, hMaint, hIfaceEq.symm, Or.inr ⟨rfl, hNeeds, hSockEq ▸ hSync2⟩⟩⟩
  rw [clockedSockets_config_gen] at hUnfold
  by_cases hGenNe : start.sockets.config_gen = cfg.stack.config_gen
  · have hBne : (start.sockets.config_gen != cfg.stack.config_gen) = false := by simp [hGenNe]
    simp only [hBne, Bool.false_eq_true, ↓reduceIte] at hUnfold
    exact finishRxPull _ (Or.inl ⟨hGenNe, rfl⟩) hUnfold
  · have hBne : (start.sockets.config_gen != cfg.stack.config_gen) = true := bne_iff_ne.mpr hGenNe
    simp only [hBne, ↓reduceIte] at hUnfold
    have hBootF := hNoBoot timed cfg now hAdv hCfg hGenNe
    have hBootC : sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp
        (clockedSockets start.sockets timed.stack.last_now) = ok false := hBootF
    rw [hBootC, Std.bind_ok] at hUnfold
    simp only [Bool.false_eq_true, ↓reduceIte] at hUnfold
    obtain ⟨preSynced, hSync1, hUnfold⟩ := Library.bind_ok_inv hUnfold
    exact finishRxPull preSynced (Or.inr ⟨hGenNe, hBootF, hSync1⟩) hUnfold

/-- Any non-bootstrap `InterfaceOf.poll` preserves `UdpSocketTableInv`
unconditionally across Location 1 slow sync, `receive_frames`, `pull_phase`
(including Location 2 slow sync), `EgressLoopRun`, and `finish_egress_poll`. -/
theorem poll_preserves_tableInv_nonbootstrap
    (tcpRows : RowsLawful TcpRows)
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (hTable : UdpSocketTableInv udp start.sockets.udp)
    (hNoBoot : ∀ (timed cfg : iface.InterfaceOf R MB) (now : time.Instant),
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (now, timed) →
      (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg →
      start.sockets.config_gen ≠ cfg.stack.config_gen →
      sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp start.sockets = ok false)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    UdpSocketTableInv udp out.sockets.udp := by
  obtain ⟨input, mid, changed, swept, hPrep, hEgress, hSweep, _, _, _⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 returned
  obtain ⟨hFac⟩ := pollBeforeEgress_factor_both_slow_sync_locations hNoBoot hPrep
  obtain ⟨n0, hCnt0, _⟩ := hTable.count
  have hFr1 : UdpSocketsPollFrame udp start.sockets.udp hFac.preSynced.udp := by
    rcases hFac.location1 with ⟨_, hEq1⟩ | ⟨_, _, hSync1⟩
    · rw [hEq1, clockedSockets_udp]; exact .refl _
    · have frame := sync_sockets_slow_pollFrame udpRows entries
        ⟨n0, by rw [clockedSockets_udp]; exact hCnt0⟩ hSync1
      rw [clockedSockets_udp] at frame
      exact frame
  have hTable1 : UdpSocketTableInv udp hFac.preSynced.udp :=
    PollFrameInvariant.of_tableInv udp hTable hFr1
  obtain ⟨n1, hCnt1, _⟩ := hTable1.count
  have hFrPrePull := pull_phase_pollFrame udpRows entries ⟨n1, hCnt1⟩ hFac.prePulled
  have hTablePrePull : UdpSocketTableInv udp hFac.prePullSocks.udp :=
    PollFrameInvariant.of_tableInv udp hTable1 hFrPrePull
  obtain ⟨nPre, hCntPre, _⟩ := hTablePrePull.count
  have hMedSpec := is_ip_medium_spec hFac.mediumEq
  have hFrRx := receive_frames_pollFrame udpRows entries ⟨nPre, hCntPre⟩
    (fun _ => ⟨fun ip => hFac.prePullMedium.trans (hFac.cfgMedium.trans (hMedSpec.1 ip)),
      fun eth => hFac.prePullMedium.trans (hFac.cfgMedium.trans (hMedSpec.2 eth))⟩)
    hFac.received
  have hTableRx : UdpSocketTableInv udp hFac.rxSocks.udp :=
    PollFrameInvariant.of_tableInv udp hTablePrePull hFrRx
  obtain ⟨nRx, hCntRx, _⟩ := hTableRx.count
  have hFrPull := pull_phase_pollFrame udpRows entries ⟨nRx, hCntRx⟩ hFac.pulled
  have hTableIn : UdpSocketTableInv udp input.state.sockets.udp :=
    PollFrameInvariant.of_tableInv udp hTableRx hFrPull
  obtain ⟨nIn, hCntIn, _⟩ := hTableIn.count
  have hFrEg := egressLoopRun_pollFrame udpRows entries ⟨nIn, hCntIn⟩ hEgress
  have hTableMid : UdpSocketTableInv udp mid.sockets.udp :=
    PollFrameInvariant.of_tableInv udp hTableIn hFrEg
  have hUdpOut := (finish_egress_poll_keeps_too_big tcpRows hSweep).2
  rw [hUdpOut]; exact hTableMid

end EgressAndPollFactorization

#print axioms egressLoopRun_pollFrame
#print axioms poll_maintenance_now_pollFrame
#print axioms pollBeforeEgress_factor_both_slow_sync_locations
#print axioms poll_preserves_tableInv_nonbootstrap

end StackGlue.Poll
