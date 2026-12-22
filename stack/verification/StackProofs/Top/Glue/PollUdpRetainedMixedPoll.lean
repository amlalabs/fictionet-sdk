import StackProofs.Top.Glue.PollUdpRetainedMixedFactor

/-! Mixed public `InterfaceOf.poll` retained-event integration on the verified
`SourceCheck.Withdrawn` translation:
1. Ties BOTH native slow-sync locations (Location 1 pre-ingress generation
   mismatch and Location 2 post-ingress `pull_phase` maintenance) to the actual
   `InterfaceOf.poll` trace, deriving `RetainedUdpStable` + exact configure,
   drain, and refresh observations + full selected-head completion via
   `retainedUdpStable_select_and_complete` with ZERO `QueueSourcesCompatible`,
   ZERO `NoDriftOrLostOnReceipt`, and ZERO `WithdrawnSourceNativePullFact`
   hypothesis.
2. Covers no-slow-sync polls (`PollNoSlowSyncReceipt`) where a retained head
   from an earlier call is still pending, retaining exact `prepare`/`emit`/
   `pull` outcomes, wire bytes, native reported reasons, and device traces.
3. Covers repeated slow syncs across another `InterfaceOf.configure` directly
   from `RetainedUdpStable` (including repeated drift, withdrawal, and an
   address returning to `Held`), and recovers `UdpConfiguredStable` /
   `MixedPollSyncAdmission.retainedSourceCompatible` ONLY when the unchanged-
   source condition holds. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section MixedPublicPollRetainedPipeline

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- **Location 1 (pre-ingress slow sync) tied to actual `InterfaceOf.poll`:**
When `InterfaceOf.poll` encounters a pre-ingress generation mismatch with live
UDP rows in `UdpConfiguredStable` + `RetainedTableAccepted`, derives
unconditionally (ZERO `QueueSourcesCompatible`, ZERO `NoDriftOrLostOnReceipt`,
ZERO withdrawn-pull hypothesis):
1. `RetainedSyncSlowRefresh`, `RetainedUdpStable`, and `TableAcceptedTags` at
   `preSynced.udp.udp` (carrying original pending requests, accepted sources,
   and exact configure/drain/refresh observations),
2. Selected-head completion via `retainedUdpStable_select_and_complete` at
   `cfg.stack.last_now` (exact emitted wire bytes for still-local/drifted sends,
   exact native `SourceNotLocal` + `Udp.refuse` + `Rechecked` for fitting
   withdrawal with NO `DoesNotFit` claim, and `DoesNotFit` for true size failure),
3. Exact poll/device observations (`PollBothSlowSyncLocations`, `RxDeviceTrace`,
   `EgressLoopRun`, `finish_egress_poll`, `answer`, and `UdpSocketTableInv`). -/
theorem mixed_poll_pre_ingress_slow_sync_retained
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q0 : RunWithConfig} {tagged0 : List (Usize × Udp.Host.PendingSend)}
    (tcpRows : RowsLawful TcpRows)
    (storage : UdpStorageLaws UdpMem)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c₀ facts₀)
    (stable : UdpConfiguredStable UdpMem c₀ facts₀ n start.sockets.udp.udp l h q0 tagged0)
    (hAcc0 : RetainedTableAccepted UdpMem (cfgWithLive c₀ q0.live) q0.res n start.sockets.udp.udp tagged0)
    (hTable : UdpSocketTableInv udp start.sockets.udp)
    (hPreMismatch : ∀ (timed cfg : iface.InterfaceOf R MB) (now : time.Instant),
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (now, timed) →
      (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg →
      start.sockets.config_gen ≠ cfg.stack.config_gen ∧
      sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp start.sockets = ok false ∧
      StackUdpSourcesValid cfg.stack)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ (input : Input) (mid : State) (changed swept : Bool)
      (fac : PollBothSlowSyncLocations driver tcp udp start timestamp input)
      (d : RetainedSyncSlowData TM UM B G C O U P Rows Addr)
      (uPreOut : fictionet_layer_udp.Udp UM U P Rows Addr),
      pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty input.state mid input.received changed ∧
      sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets) ∧
      iface.poll_result_of (changed || swept) = ok answer ∧
      mid.ifaceState = out.ifaceState ∧ mid.dev = out.dev ∧
      UdpSocketTableInv udp out.sockets.udp ∧
      iface.InterfaceOf.sync_sockets_slow tcp udp fac.cfg start.sockets = ok fac.preSynced ∧
      RetainedSyncSlowRefresh tcp udp c₀ facts₀ n fac.cfg start.sockets fac.preSynced l h q0 d ∧
      RetainedUdpStable UdpMem c₀ facts₀ n fac.preSynced.udp.udp
        (l.map RetainedUdpEvent.configured ++ d.addedRetainedEvents)
        (h ++ pullHistoryOfReports d.reports)
        { res := d.qDrained.res, live := some d.lvFinal } d.taggedDrained ∧
      TableAcceptedTags UdpMem n uPreOut ∧
      UdpSocketTableInv udp fac.preSynced.udp ∧
      RetainedRefreshPreservation UdpMem c₀ facts₀ (cfgWithLive c₀ d.qDrained.live) d.lvFinal
        uPreOut fac.preSynced.udp.udp ((l ++ d.drainEvents).map RetainedUdpEvent.configured)
        (h ++ pullHistoryOfReports d.reports) d.qDrained n d.taggedDrained ∧
      RetainedSelectedCompletion UdpMem c₀ (cfgWithLive c₀ d.qDrained.live) facts₀ d.lvFinal
        fac.preSynced.udp.udp ((l ++ d.drainEvents).map RetainedUdpEvent.configured)
        (h ++ pullHistoryOfReports d.reports) d.qDrained n d.taggedDrained fac.cfg.stack.last_now := by
  obtain ⟨input, mid, changed, swept, hPrep, hEgress, hSweep, hAns, hIfaceEq, hDevEq⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 returned
  have hNoBoot : ∀ timed cfg now,
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (now, timed) →
      (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg →
      start.sockets.config_gen ≠ cfg.stack.config_gen →
      sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp start.sockets = ok false :=
    fun t c nw hA hC _ => (hPreMismatch t c nw hA hC).2.1
  obtain ⟨fac⟩ := pollBeforeEgress_factor_both_slow_sync_locations hNoBoot hPrep
  obtain ⟨hNeGen, _, hSrcValid⟩ := hPreMismatch fac.timed fac.cfg input.now fac.advanced fac.routed
  have hSync1 : iface.InterfaceOf.sync_sockets_slow tcp udp fac.cfg start.sockets = ok fac.preSynced := by
    rcases fac.location1 with ⟨hEq, _⟩ | ⟨_, _, hS⟩
    · exact (hNeGen hEq).elim
    · exact hS
  obtain ⟨d, uPreOut, ref, presOut, hPreTagsOut, hStabOut, hTablePre, hQuietPre, _, _⟩ :=
    retainedUdpStable_of_sync_sockets_slow storage entries addresses layerFacts hSrcValid stable hAcc0 hTable hSync1
  have hTableOut := poll_preserves_tableInv_nonbootstrap tcpRows storage.rows entries hTable hNoBoot returned
  have hComp := retainedUdpStable_select_and_complete UdpMem (UdpLayerRfc.Lawful.of_chain storage.metas)
    (udpRowsOkOfLawful storage.rows)
    (by
      have hLogEq : l.map RetainedUdpEvent.configured ++ d.addedRetainedEvents =
          ((l ++ d.drainEvents).map RetainedUdpEvent.configured) ++ [.refresh d.lvFinal] := by
        simp [RetainedSyncSlowData.addedRetainedEvents, List.map_append, List.append_assoc]
      rw [← hLogEq]; exact hStabOut)
    presOut hQuietPre fac.cfg.stack.last_now
  exact ⟨input, mid, changed, swept, fac, d, uPreOut, hPrep, hEgress, hSweep, hAns, hIfaceEq, hDevEq,
    hTableOut, hSync1, ref, hStabOut, hPreTagsOut, hTablePre, presOut, hComp⟩

/-- **Location 2 (post-ingress `pull_phase` slow sync) tied to actual `InterfaceOf.poll`:**
When `InterfaceOf.poll` runs `sync_sockets_slow` inside `pull_phase` (after
ingress frames and `poll_maintenance_now`, right at the entry to `egress_loop`)
with `maintSocks` in `UdpConfiguredStable` + `RetainedTableAccepted`, derives
`RetainedUdpStable` at `input.state.sockets.udp.udp` (ZERO `QueueSourcesCompatible`,
ZERO `NoDriftOrLostOnReceipt`, ZERO withdrawn-pull hypothesis), full
selected-head completion via `retainedUdpStable_select_and_complete` at egress
entry, exact `RxDeviceTrace`, `EgressLoopRun`, `finish_egress_poll`, `answer`,
and `UdpSocketTableInv udp out.sockets.udp`. -/
theorem mixed_poll_post_ingress_slow_sync_retained
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (tcpRows : RowsLawful TcpRows)
    (storage : UdpStorageLaws UdpMem)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c₀ facts₀)
    (hTable : UdpSocketTableInv udp start.sockets.udp)
    (hNoBoot : ∀ (timed cfg : iface.InterfaceOf R MB) (now : time.Instant),
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (now, timed) →
      (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg →
      start.sockets.config_gen ≠ cfg.stack.config_gen →
      sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp start.sockets = ok false)
    (hAtLoc2 : ∀ (input : Input) (fac : PollBothSlowSyncLocations driver tcp udp start timestamp input),
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      fac.maintChanged = true ∧
      facade.needs_config_sync fac.maintSocks.config_gen fac.maintStack.config_gen = ok true ∧
      StackUdpSourcesValid fac.maintStack ∧
      ∃ l h q0 tagged0,
        UdpConfiguredStable UdpMem c₀ facts₀ n fac.maintSocks.udp.udp l h q0 tagged0 ∧
        RetainedTableAccepted UdpMem (cfgWithLive c₀ q0.live) q0.res n fac.maintSocks.udp.udp tagged0)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ (input : Input) (mid : State) (changed swept : Bool)
      (fac : PollBothSlowSyncLocations driver tcp udp start timestamp input)
      (l : List UdpConfiguredEvent) (h : List UdpPullHistoryItem)
      (q0 : RunWithConfig) (d : RetainedSyncSlowData TM UM B G C O U P Rows Addr)
      (uPreOut : fictionet_layer_udp.Udp UM U P Rows Addr),
      pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty input.state mid input.received changed ∧
      sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets) ∧
      iface.poll_result_of (changed || swept) = ok answer ∧
      mid.ifaceState = out.ifaceState ∧ mid.dev = out.dev ∧
      UdpSocketTableInv udp out.sockets.udp ∧
      iface.InterfaceOf.sync_sockets_slow tcp udp { fac.rxIface with stack := fac.maintStack } fac.maintSocks =
        ok input.state.sockets ∧
      RetainedSyncSlowRefresh tcp udp c₀ facts₀ n { fac.rxIface with stack := fac.maintStack }
        fac.maintSocks input.state.sockets l h q0 d ∧
      RetainedUdpStable UdpMem c₀ facts₀ n input.state.sockets.udp.udp
        (l.map RetainedUdpEvent.configured ++ d.addedRetainedEvents)
        (h ++ pullHistoryOfReports d.reports)
        { res := d.qDrained.res, live := some d.lvFinal } d.taggedDrained ∧
      TableAcceptedTags UdpMem n uPreOut ∧
      RetainedRefreshPreservation UdpMem c₀ facts₀ (cfgWithLive c₀ d.qDrained.live) d.lvFinal
        uPreOut input.state.sockets.udp.udp ((l ++ d.drainEvents).map RetainedUdpEvent.configured)
        (h ++ pullHistoryOfReports d.reports) d.qDrained n d.taggedDrained ∧
      RetainedSelectedCompletion UdpMem c₀ (cfgWithLive c₀ d.qDrained.live) facts₀ d.lvFinal
        input.state.sockets.udp.udp ((l ++ d.drainEvents).map RetainedUdpEvent.configured)
        (h ++ pullHistoryOfReports d.reports) d.qDrained n d.taggedDrained fac.maintStack.last_now := by
  obtain ⟨input, mid, changed, swept, hPrep, hEgress, hSweep, hAns, hIfaceEq, hDevEq⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 returned
  obtain ⟨fac⟩ := pollBeforeEgress_factor_both_slow_sync_locations hNoBoot hPrep
  obtain ⟨hChg, hNeeds, hSrcValid, l, h, q0, tagged0, hStabM, hAccM⟩ := hAtLoc2 input fac hPrep
  have hSync2 : iface.InterfaceOf.sync_sockets_slow tcp udp { fac.rxIface with stack := fac.maintStack }
      fac.maintSocks = ok input.state.sockets := by
    rcases fac.location2 with ⟨hNo2, _⟩ | ⟨_, _, hS2⟩
    · rcases hNo2 with hF | hNF
      · rw [hChg] at hF; cases hF
      · rw [hNeeds] at hNF; cases Library.ok_inj hNF
    · exact hS2
  obtain ⟨n0, hCnt0, _⟩ := hTable.count
  have hFr1 : UdpSocketsPollFrame udp start.sockets.udp fac.preSynced.udp := by
    rcases fac.location1 with ⟨_, hEq1⟩ | ⟨_, _, hS1⟩
    · rw [hEq1]; exact .refl _
    · exact sync_sockets_slow_pollFrame storage.rows entries ⟨n0, hCnt0⟩ hS1
  have hTable1 := PollFrameInvariant.of_tableInv udp hTable hFr1
  obtain ⟨n1, hCnt1, _⟩ := hTable1.count
  have hTablePre := PollFrameInvariant.of_tableInv udp hTable1
    (pull_phase_pollFrame storage.rows entries ⟨n1, hCnt1⟩ fac.prePulled)
  obtain ⟨nPre, hCntPre, _⟩ := hTablePre.count
  have hMedSpec := is_ip_medium_spec fac.mediumEq
  have hTableRx := PollFrameInvariant.of_tableInv udp hTablePre
    (receive_frames_pollFrame storage.rows entries ⟨nPre, hCntPre⟩
      (fun _ => ⟨fun ip => fac.prePullMedium.trans (fac.cfgMedium.trans (hMedSpec.1 ip)),
                 fun eth => fac.prePullMedium.trans (fac.cfgMedium.trans (hMedSpec.2 eth))⟩)
      fac.received)
  obtain ⟨nRx, hCntRx, _⟩ := hTableRx.count
  have hTableMaint := PollFrameInvariant.of_tableInv udp hTableRx
    (poll_maintenance_now_pollFrame storage.rows entries ⟨nRx, hCntRx⟩ fac.maintained)
  obtain ⟨d, uPreOut, ref, presOut, hPreTagsOut, hStabOut, _, hQuietOut, _, _⟩ :=
    retainedUdpStable_of_sync_sockets_slow storage entries addresses layerFacts hSrcValid hStabM hAccM hTableMaint hSync2
  have hTableOut := poll_preserves_tableInv_nonbootstrap tcpRows storage.rows entries hTable hNoBoot returned
  have hComp := retainedUdpStable_select_and_complete UdpMem (UdpLayerRfc.Lawful.of_chain storage.metas)
    (udpRowsOkOfLawful storage.rows)
    (by
      have hLogEq : l.map RetainedUdpEvent.configured ++ d.addedRetainedEvents =
          ((l ++ d.drainEvents).map RetainedUdpEvent.configured) ++ [.refresh d.lvFinal] := by
        simp [RetainedSyncSlowData.addedRetainedEvents, List.map_append, List.append_assoc]
      rw [← hLogEq]; exact hStabOut)
    presOut hQuietOut fac.maintStack.last_now
  exact ⟨input, mid, changed, swept, fac, l, h, q0, d, uPreOut,
    hPrep, hEgress, hSweep, hAns, hIfaceEq, hDevEq, hTableOut, hSync2, ref, hStabOut,
    hPreTagsOut, presOut, hComp⟩

/-- **No-slow-sync poll with a pending retained head from an earlier call:**
When `PollNoSlowSyncReceipt` rules out both Location 1 and Location 2 slow
syncs during `InterfaceOf.poll`, and `input.state.sockets.udp.udp` still holds
a refreshed `RetainedUdpStable` state from an earlier refresh, derives BOTH the
exact selected-head `prepare`/`emit`/`unsent`/`deferred`/`pull` completion
(`retainedUdpStable_select_and_complete`, ZERO withdrawn-pull hypothesis) AND
exact poll/device observations (`RxDeviceTrace`, `EgressLoopRun`,
`finish_egress_poll`, `answer`, and `UdpSocketTableInv udp out.sockets.udp`). -/
theorem mixed_poll_no_slow_sync_retained_head
    {c₀ cOld : Cfg} {facts₀ : Udp.Host.Facts} {lv : UdpLiveCfg} {n : Usize}
    {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (tcpRows : RowsLawful TcpRows)
    (storage : UdpStorageLaws UdpMem)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (hTable : UdpSocketTableInv udp start.sockets.udp)
    (hNoSync : PollNoSlowSyncReceipt driver tcp udp start timestamp)
    (hRetainedAtEgress : ∀ (input : Input),
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      ∃ uPre lPre h qPre tagged,
        RetainedUdpStable UdpMem c₀ facts₀ n input.state.sockets.udp.udp
          (lPre ++ [.refresh lv]) h { res := qPre.res, live := some lv } tagged ∧
        RetainedRefreshPreservation UdpMem c₀ facts₀ cOld lv uPre input.state.sockets.udp.udp
          lPre h qPre n tagged ∧
        input.state.sockets.udp.udp.send_error = none)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ (input : Input) (mid : State) (changed swept : Bool)
      (fac : PollBothSlowSyncLocations driver tcp udp start timestamp input)
      (uPre : fictionet_layer_udp.Udp UM U P Rows Addr)
      (lPre : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
      (qPre : RunWithConfig) (tagged : List (Usize × Udp.Host.PendingSend)),
      pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty input.state mid input.received changed ∧
      sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets) ∧
      iface.poll_result_of (changed || swept) = ok answer ∧
      mid.ifaceState = out.ifaceState ∧ mid.dev = out.dev ∧
      UdpSocketTableInv udp out.sockets.udp ∧
      fac.preSynced = start.sockets ∧
      input.state.sockets = fac.maintSocks ∧
      RetainedUdpStable UdpMem c₀ facts₀ n input.state.sockets.udp.udp
        (lPre ++ [.refresh lv]) h { res := qPre.res, live := some lv } tagged ∧
      RetainedRefreshPreservation UdpMem c₀ facts₀ cOld lv uPre input.state.sockets.udp.udp
        lPre h qPre n tagged ∧
      RetainedSelectedCompletion UdpMem c₀ cOld facts₀ lv input.state.sockets.udp.udp
        lPre h qPre n tagged input.state.ifaceState.stack.last_now := by
  obtain ⟨input, mid, changed, swept, hPrep, hEgress, hSweep, hAns, hIfaceEq, hDevEq⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 returned
  have hNoBoot : ∀ timed cfg now,
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (now, timed) →
      (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg →
      start.sockets.config_gen ≠ cfg.stack.config_gen →
      sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp start.sockets = ok false := by
    intro timed cfg now hA hC hNe
    have hMed : ∃ isIp, Stack.is_ip_medium start.ifaceState.stack = ok isIp := by
      unfold pollBeforeEgress at hPrep; obtain ⟨isIp, hM, _⟩ := Library.bind_ok_inv hPrep; exact ⟨isIp, hM⟩
    obtain ⟨isIp, hM⟩ := hMed
    exact (hNe (hNoSync isIp now timed cfg hM hA hC).1.symm).elim
  obtain ⟨fac⟩ := pollBeforeEgress_factor_both_slow_sync_locations hNoBoot hPrep
  obtain ⟨hGenEq, _, hMaintNoSync⟩ := hNoSync input.isIp input.now fac.timed fac.cfg fac.mediumEq fac.advanced fac.routed
  have hPreEq : fac.preSynced = start.sockets := by
    rcases fac.location1 with ⟨_, hEq⟩ | ⟨hNe, _, _⟩
    · exact hEq
    · exact (hNe hGenEq.symm).elim
  have hMaintEq : input.state.sockets = fac.maintSocks := by
    rcases fac.location2 with ⟨_, hEq⟩ | ⟨hChg, hNeeds, _⟩
    · exact hEq
    · have hR := hMaintNoSync fac.prePullEmpty fac.prePullIface fac.prePullSocks
        input.received fac.rxIface input.state.dev fac.rxSocks
        fac.maintChanged fac.maintStack fac.maintSocks (hPreEq ▸ fac.prePulled) fac.received fac.maintained
      rcases hR with hF | hNF
      · rw [hChg] at hF; cases hF
      · rw [hNeeds] at hNF; cases Library.ok_inj hNF
  have hTableOut := poll_preserves_tableInv_nonbootstrap tcpRows storage.rows entries hTable hNoBoot returned
  obtain ⟨uPre, lPre, h, qPre, tagged, hStab, pres, hQuiet⟩ := hRetainedAtEgress input hPrep
  have hComp := retainedUdpStable_select_and_complete UdpMem (UdpLayerRfc.Lawful.of_chain storage.metas)
    (udpRowsOkOfLawful storage.rows) hStab pres hQuiet input.state.ifaceState.stack.last_now
  exact ⟨input, mid, changed, swept, fac, uPre, lPre, h, qPre, tagged,
    hPrep, hEgress, hSweep, hAns, hIfaceEq, hDevEq, hTableOut, hPreEq, hMaintEq,
    hStab, pres, hComp⟩

/-- **Repeated slow sync across another `InterfaceOf.configure` directly from
`RetainedUdpStable`:**
Consumes an already-refreshed `RetainedUdpStable` after a prior drift or
withdrawal, runs another `InterfaceOf.configure`, and then runs a second real
`InterfaceOf.poll` whose pre-ingress slow sync refreshes `RetainedUdpStable`
directly at the new configuration (covering repeated drift, withdrawal to
`SourceCheck.Withdrawn`, or an address returning to `SourceCheck.Held` —
ZERO `QueueSourcesCompatible`, ZERO `NoDriftOrLostOnReceipt`, ZERO withdrawn-
pull hypothesis). -/
theorem mixed_poll_retained_configure_then_second_poll
    {c₀ cOld : Cfg} {facts₀ : Udp.Host.Facts} {lv₁ : UdpLiveCfg} {n : Usize}
    {uPre₁ : fictionet_layer_udp.Udp UM U P Rows Addr}
    {s₁ s₂ : iface.InterfaceOf R MB} {dev₁ : D} {ss₁ : Socks} {out : State}
    {addressing : iface.Addressing} {applied : Bool}
    {timestamp : time.Instant} {answer : iface.PollResult}
    {lPre : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {qPre : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (tcpRows : RowsLawful TcpRows)
    (storage : UdpStorageLaws UdpMem)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp)
    (hOkOld : CfgOk cOld)
    (hCntPre₁ : (udpRowsOf udp).count uPre₁.rows = ok n)
    (hPreTags₁ : TableAcceptedTags UdpMem n uPre₁)
    (hCap0 : cOld.cap = c₀.cap) (hEph0 : cOld.ephemeralKey = c₀.ephemeralKey)
    (hSlots0 : cOld.slotCount = c₀.slotCount) (hBoot0 : cOld.boot = c₀.boot)
    (hStable₁ : RetainedUdpStable UdpMem c₀ facts₀ n ss₁.udp.udp
      (lPre ++ [.refresh lv₁]) h { res := qPre.res, live := some lv₁ } tagged)
    (pres₁ : RetainedRefreshPreservation UdpMem c₀ facts₀ cOld lv₁ uPre₁ ss₁.udp.udp
      lPre h qPre n tagged)
    (hQuiet₁ : ss₁.udp.udp.send_error = none)
    (hTable₁ : UdpSocketTableInv udp ss₁.udp)
    (_hConf : iface.InterfaceOf.configure s₁ addressing = ok (applied, s₂))
    (hPreMismatch₂ : ∀ (timed cfg : iface.InterfaceOf R MB) (now : time.Instant),
      iface.InterfaceOf.advance_time s₂ timestamp = ok (now, timed) →
      (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg →
      ss₁.config_gen ≠ cfg.stack.config_gen ∧
      sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp ss₁ = ok false ∧
      StackUdpSourcesValid cfg.stack ∧
      AllFrontsFitBelow UdpMem ss₁.udp.udp.rows cfg.stack.sizes.1 cfg.stack.sizes.2 n)
    (returned₂ : iface.InterfaceOf.poll driver tcp udp s₂ timestamp dev₁ ss₁ =
      ok (answer, out.toTuple)) :
    ∃ (input : Input) (mid : State) (changed swept : Bool)
      (fac : PollBothSlowSyncLocations driver tcp udp ⟨s₂, dev₁, ss₁⟩ timestamp input)
      (uPre₂ : fictionet_layer_udp.Udp UM U P Rows Addr),
      let lv₂ : UdpLiveCfg :=
        { s4 := UdpEffect.source4Of fac.cfg.stack.sources.1 (addressListsOf fac.cfg.stack.addresses),
          s6 := fac.cfg.stack.sources.2, addrs := addressListsOf fac.cfg.stack.addresses,
          z4 := fac.cfg.stack.sizes.1, z6 := fac.cfg.stack.sizes.2 }
      pollBeforeEgress driver tcp udp ⟨s₂, dev₁, ss₁⟩ timestamp = ok input ∧
      EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty input.state mid input.received changed ∧
      sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets) ∧
      iface.poll_result_of (changed || swept) = ok answer ∧
      UdpSocketTableInv udp out.sockets.udp ∧
      RetainedRefreshPreservation UdpMem c₀ facts₀
        { cOld with z4 := fac.cfg.stack.sizes.1, z6 := fac.cfg.stack.sizes.2 } lv₂
        uPre₂ fac.preSynced.udp.udp (lPre ++ [.refresh lv₁]) h
        { res := qPre.res, live := some lv₁ } n tagged ∧
      TableAcceptedTags UdpMem n uPre₂ ∧
      RetainedUdpStable UdpMem c₀ facts₀ n fac.preSynced.udp.udp
        ((lPre ++ [.refresh lv₁]) ++ [.refresh lv₂]) h
        { res := qPre.res, live := some lv₂ } tagged ∧
      UdpSocketTableInv udp fac.preSynced.udp ∧
      RetainedSelectedCompletion UdpMem c₀
        { cOld with z4 := fac.cfg.stack.sizes.1, z6 := fac.cfg.stack.sizes.2 } facts₀ lv₂
        fac.preSynced.udp.udp (lPre ++ [.refresh lv₁]) h
        { res := qPre.res, live := some lv₁ } n tagged fac.cfg.stack.last_now := by
  obtain ⟨input, mid, changed, swept, hPrep, hEgress, hSweep, hAns, _, _⟩ :=
    (public_poll_run_iff driver tcp udp ⟨s₂, dev₁, ss₁⟩ out timestamp answer).1 returned₂
  have hNoBoot : ∀ timed cfg now,
      iface.InterfaceOf.advance_time s₂ timestamp = ok (now, timed) →
      (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg →
      ss₁.config_gen ≠ cfg.stack.config_gen →
      sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp ss₁ = ok false :=
    fun t c nw hA hC _ => (hPreMismatch₂ t c nw hA hC).2.1
  obtain ⟨fac⟩ := pollBeforeEgress_factor_both_slow_sync_locations hNoBoot hPrep
  obtain ⟨hNeGen, _, hSrcValid, hFits⟩ := hPreMismatch₂ fac.timed fac.cfg input.now fac.advanced fac.routed
  have hSync2 : iface.InterfaceOf.sync_sockets_slow tcp udp fac.cfg ss₁ = ok fac.preSynced := by
    rcases fac.location1 with ⟨hEq, _⟩ | ⟨_, _, hS⟩
    · exact (hNeGen hEq).elim
    · exact hS
  obtain ⟨uPre₂, pres₂, hPreTags₂, hStab₂, hTablePre₂, hQuiet₂, _⟩ :=
    retainedUdpStable_of_retained_sync_sockets_slow storage entries addresses hSrcValid
      hOkOld hCntPre₁ hPreTags₁ hCap0 hEph0 hSlots0 hBoot0 hStable₁ pres₁ hQuiet₁ hTable₁ hFits hSync2
  have hTableOut := poll_preserves_tableInv_nonbootstrap tcpRows storage.rows entries
    (start := ⟨s₂, dev₁, ss₁⟩) hTable₁ hNoBoot returned₂
  have hComp₂ := retainedUdpStable_select_and_complete UdpMem (UdpLayerRfc.Lawful.of_chain storage.metas)
    (udpRowsOkOfLawful storage.rows) (qPre := { res := qPre.res, live := some lv₁ }) hStab₂ pres₂ hQuiet₂ fac.cfg.stack.last_now
  exact ⟨input, mid, changed, swept, fac, uPre₂, hPrep, hEgress, hSweep, hAns, hTableOut,
    pres₂, hPreTags₂, hStab₂, hTablePre₂, hComp₂⟩

/-- **Unchanged-source recovery into `MixedPollSyncAdmission`:**
Whenever a slow sync keeps `(s4, s6, addrs)` unchanged, recovers exact
`UdpConfiguredStableRel`, `udpConfiguredForm` history projections, and
`QueueSourcesCompatible` directly — discharging `MixedPollSyncAdmission.retainedSourceCompatible`
so `closed_full_range_mixed_lifecycle_then_poll_{native_tx,exact_tx}` recovers
`AdmittedClosedMixedOutcome`, `PublicPollStepObservation`, and `PollStepTrace`
verbatim on unchanged-source calls. -/
theorem mixed_poll_retained_unchanged_source_recovery
    {before : State} {timestamp : time.Instant}
    (storage : UdpStorageLaws UdpMem)
    (hSameSources : ∀ (c : Cfg) (facts : Udp.Host.Facts) (n : Usize),
      LayerFactsOf c facts →
      ∀ {s : iface.InterfaceOf R MB} {ss ss' : Socks}
        {log history q tagged addrs uPre uSized uDrained uChecked tMtu
         log' history' q' pending},
        LowerStackReady s.stack → PrefixUdp.socketReady udp ss → StackUdpSourcesValid s.stack →
        UdpConfiguredStable UdpMem c facts n ss.udp.udp log history q tagged →
        SyncSocketsSlowSteps tcp udp s ss ss' addrs uPre uSized uDrained uChecked tMtu →
        UdpConfiguredRel UdpMem c facts n uDrained log' history' q' pending →
        HasPendingSources UdpMem c uDrained q'
          (Machines.Calls.ups (projectUdpHistory history')) n pending
          s.stack.sources.1 s.stack.sources.2 (addressListsOf s.stack.addresses) →
        (∀ p ∈ q'.res.udp.sending, p ∈ q.res.udp.sending) →
        UdpEffect.source4Of s.stack.sources.1 (addressListsOf s.stack.addresses) = (cfgWithLive c q'.live).s4 ∧
        s.stack.sources.2 = (cfgWithLive c q'.live).s6 ∧
        addressListsOf s.stack.addresses = (cfgWithLive c q'.live).addrs) :
    MixedPollSyncAdmission driver tcp udp before timestamp := by
  refine .retainedSourceCompatible fun c facts n hLf s ss ss' log history q tagged addrs
      uPre uSized uDrained uChecked tMtu log' history' q' pending hLow hSock hSrc hStab hSteps
      hRelD hPendD hSub => ?_
  obtain ⟨hS4, hS6, hAddrs⟩ := hSameSources c facts n hLf hLow hSock hSrc hStab hSteps hRelD hPendD hSub
  have hRec := udp_check_sources_retained_readback storage.metas storage.rows hRelD hPendD
    (Or.inl hSteps.postDrainEmpty) hSteps.checkSources
  have hOkOld : CfgOk (cfgWithLive c q'.live) := by
    cases hM : hRelD.mode with
    | synced sm =>
      cases sm with | normal _ b => exact b.sim.config.cfg_ok | unfit _ _ _ _ _ _ b => exact b.sim.config.cfg_ok
    | pendingCheck _ sm =>
      cases sm with | normal _ b => exact b.sim.config.cfg_ok | unfit _ _ _ _ _ _ b => exact b.sim.config.cfg_ok
  have hNo := (noDriftOrLost_of_same_sources hRec hOkOld hS4 hS6 hAddrs).1
  exact (hRec.queueSourcesCompatible_iff_no_drift_or_lost).mpr hNo

end MixedPublicPollRetainedPipeline

#print axioms mixed_poll_pre_ingress_slow_sync_retained
#print axioms mixed_poll_post_ingress_slow_sync_retained
#print axioms mixed_poll_no_slow_sync_retained_head
#print axioms mixed_poll_retained_configure_then_second_poll
#print axioms mixed_poll_retained_unchanged_source_recovery

end StackGlue.Poll
