import StackProofs.Top.Glue.PollUdpRetainedSourceModel
import UdpLayer.Top.Form.RetainedLaws
import StackProofs.Top.Glue.PollUdpRetainedReachability
import StackProofs.Top.Glue.PollConfiguredEvolvingUdpSync
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedUdpSync

/-! Source-refresh transition over `RetainedCheckSourcesReceipt`:
1. Preserves every original tagged request, committed source, payload, and
   per-socket FIFO position across `Udp.check_sources` without requiring
   `QueueSourcesCompatible`, empty queues, or unchanged defaults.
2. Lifts whole-call `InterfaceOf.sync_sockets_slow` (including post-check
   `Udp.unblocked`) into `retainedUdpForm` with exact row/entry readback.
3. Exposes the exact projection from the source-refresh theorem back to
   `UdpConfiguredStableRel`, `StagedUdpSyncBatchStepWhen`, and
   `StagedUdpSyncBatchStepWhenSocket` for mixed-lifecycle callers whenever
   drift and ordinary source loss are excluded (including unchanged sources). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section RefreshTransition

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsRef (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Complete source-refresh transition witness over `RetainedCheckSourcesReceipt`:
updates live configuration from `cOld` to `cfgWithLive c₀ (some lvNew)` while
preserving `tagged`, `q.res`, every row's FIFO order, every original request,
selected source, payload, and `retainedUdpForm` run/Kept evidence without
`QueueSourcesCompatible`, empty queues, or unchanged defaults. -/
structure RetainedRefreshPreservation (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (cOld : Cfg) (lvNew : UdpLiveCfg)
    (s s' : UdpState) (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
    (q : RunWithConfig) (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  receipt : RetainedCheckSourcesReceipt mem cOld (cfgWithLive c₀ (some lvNew))
    s s' q.res (ups (projectUdpHistory h)) n tagged
  run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
    (l ++ [.refresh lvNew]) { q with live := some lvNew }
  kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ [.refresh lvNew]) h

/-- Every queued send across every populated socket row preserves its original
tagged request, committed source, payload bytes, and exact FIFO position
through `RetainedRefreshPreservation`. -/
theorem RetainedRefreshPreservation.entry_preserved
    {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {cOld : Cfg} {lvNew : UdpLiveCfg}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (pres : RetainedRefreshPreservation mem c₀ facts₀ cOld lvNew s s' l h q n tagged)
    {j : Usize} {sock' : Socket U P} (hj : j.val < n.val)
    (hRow' : (uRowsRef mem).row s'.rows j = ok (some sock')) :
    ∃ sock es es' met met' pay,
      (uRowsRef mem).row s.rows j = ok (some sock) ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.tx es met pay ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock'.tx es' met' pay ∧
      es.length = (pendingAtRow j tagged).length ∧
      es'.length = (pendingAtRow j tagged).length ∧
      ∀ k (hk1 : k < es.length) (hk2 : k < es'.length) (hkp : k < (pendingAtRow j tagged).length),
        let m := es[k]'hk1
        let m' := es'[k]'hk2
        let ps := (pendingAtRow j tagged)[k]'hkp
        m'.local = m.local ∧ m'.remote = m.remote ∧ m'.port = m.port ∧
        m'.offset = m.offset ∧ m'.len = m.len ∧
        ps.reportedSource = some (toAddress m'.local) ∧
        octs (octetsOf pay.val m') = ps.request.data ∧
        RetainedSendEntry cOld (cfgWithLive c₀ (some lvNew)) pay.val m m' ps := by
  obtain ⟨sock, hRow, hrc⟩ := pres.receipt.rowSome j sock' hj hRow'
  obtain ⟨es, es', met, met', pay, hV, hV', _, hL1, hL2, _, _, hEntries⟩ := hrc.txReadback
  refine ⟨sock, es, es', met, met', pay, hRow, hV, hV', hL1, hL2, fun k hk1 hk2 hkp => ?_⟩
  have ent := hEntries k hk1 hk2 hkp
  exact ⟨ent.localEq, ent.remoteEq, ent.portEq, ent.offsetEq, ent.lenEq,
    ent.reported, ent.data, ent⟩

/-- Unconditional source-refresh transition directly over any
`RetainedCheckSourcesReceipt` and prior `retainedUdpForm` run/Kept. -/
theorem retained_refresh_of_checkSourcesReceipt
    {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {cOld : Cfg} {lvNew : UdpLiveCfg}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld (cfgWithLive c₀ (some lvNew))
      s s' q.res (ups (projectUdpHistory h)) n tagged)
    (hRun : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q)
    (hKept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h) :
    RetainedRefreshPreservation mem c₀ facts₀ cOld lvNew s s' l h q n tagged :=
  let ⟨hRun', hKept'⟩ := retainedUdpForm_refresh_step lvNew hRun hKept
  ⟨rec, hRun', hKept'⟩

/-- Source-refresh transition directly from `UdpConfiguredRel` + `HasPendingSources`
+ `Udp.check_sources`, with zero `QueueSourcesCompatible` or empty-queue premise. -/
theorem retained_refresh_of_configured_check_sources
    {mem : memory.Memory UM U P Rows Addr}
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsRef mem))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {raw4 : U32} {raw6 : U128} {targetAddrs : UdpEffect.AddressLists}
    (rel : UdpConfiguredRel mem c₀ facts₀ n s l h q tagged)
    (hPend : HasPendingSources mem c₀ s q (ups (projectUdpHistory h)) n tagged raw4 raw6 targetAddrs)
    (notUnfit : s.send_error = none ∨ s.send_error_at ≠ UNFIT)
    (run : Udp.check_sources mem s = ok s') :
    let cOld := cfgWithLive c₀ q.live
    let lvNew : UdpLiveCfg :=
      { s4 := UdpEffect.source4Of raw4 targetAddrs, s6 := raw6, addrs := targetAddrs,
        z4 := cOld.z4, z6 := cOld.z6 }
    RetainedRefreshPreservation mem c₀ facts₀ cOld lvNew s s'
      (l.map RetainedUdpEvent.configured) h q n tagged := by
  intro cOld lvNew
  have hRec := udp_check_sources_retained_readback hM hRows rel hPend notUnfit run
  obtain ⟨hRunRet, hKeptRet⟩ := udpConfiguredForm_lift_retained rel.run rel.kept
  exact retained_refresh_of_checkSourcesReceipt hRec hRunRet hKeptRet

/-- Unchanged-source (or general drift/loss-free) projection from
`RetainedRefreshPreservation` back into `UdpConfiguredRel` and `UdpSizeNormalBody`. -/
theorem RetainedRefreshPreservation.toConfiguredRel_of_noDriftOrLost
    {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {cOld : Cfg} {lvNew : UdpLiveCfg}
    {s s' : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (pres : RetainedRefreshPreservation mem c₀ facts₀ cOld lvNew s s'
      (l.map RetainedUdpEvent.configured) h q n tagged)
    (hNo : NoDriftOrLostOnReceipt pres.receipt)
    (hNotUnfit : s'.send_error = none ∨ s'.send_error_at ≠ UNFIT) :
    UdpConfiguredRel mem c₀ facts₀ n s' (l ++ [.configure lvNew]) h { q with live := some lvNew } tagged ∧
    UdpSizeNormalBody mem (cfgWithLive c₀ (some lvNew)) s' q.res (ups (projectUdpHistory h)) n tagged := by
  have hAllProj : ∀ ev ∈ l.map RetainedUdpEvent.configured ++ [.refresh lvNew], RetainedEventProjects ev := by
    intro ev hev
    rcases List.mem_append.mp hev with hL | hR
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hL; trivial
    · rcases List.mem_singleton.mp hR with rfl; trivial
  obtain ⟨hRunCfg, hKeptCfg⟩ := retainedUdpForm_project_to_configured pres.run pres.kept hAllProj
  have hMapEq : (l.map RetainedUdpEvent.configured ++ [RetainedUdpEvent.refresh lvNew]).map RetainedUdpEvent.toConfigured =
      l ++ [.configure lvNew] := by
    simp [List.map_append, List.map_map, RetainedUdpEvent.toConfigured, Function.comp_def]
  rw [hMapEq] at hRunCfg hKeptCfg
  have hCompat := (pres.receipt.queueSourcesCompatible_iff_no_drift_or_lost).mpr hNo
  have hBody := pres.receipt.toNormalBody_of_compatible hCompat
  exact ⟨⟨hRunCfg, hKeptCfg, .synced (.normal hNotUnfit hBody)⟩, hBody⟩

/-- Unchanged sources and addresses (`s4`, `s6`, `addrs`) project any
`RetainedRefreshPreservation` directly back to `UdpConfiguredRel` and
`UdpSizeNormalBody`. -/
theorem RetainedRefreshPreservation.toConfiguredRel_of_same_sources
    {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {cOld : Cfg} {lvNew : UdpLiveCfg}
    {s s' : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (pres : RetainedRefreshPreservation mem c₀ facts₀ cOld lvNew s s'
      (l.map RetainedUdpEvent.configured) h q n tagged)
    (hOkOld : CfgOk cOld)
    (hS4 : lvNew.s4 = cOld.s4) (hS6 : lvNew.s6 = cOld.s6) (hAddrs : lvNew.addrs = cOld.addrs)
    (hNotUnfit : s'.send_error = none ∨ s'.send_error_at ≠ UNFIT) :
    UdpConfiguredRel mem c₀ facts₀ n s' (l ++ [.configure lvNew]) h { q with live := some lvNew } tagged ∧
    UdpSizeNormalBody mem (cfgWithLive c₀ (some lvNew)) s' q.res (ups (projectUdpHistory h)) n tagged := by
  have hNo := (noDriftOrLost_of_same_sources pres.receipt hOkOld hS4 hS6 hAddrs).1
  exact pres.toConfiguredRel_of_noDriftOrLost hNo hNotUnfit

/-- Exact readback of `(udpLayer mem).unblocked` on any
`RetainedCheckSourcesReceipt`: clears only `deferred` / `deferred_at`, leaving
`send_error`, `SimConfig`, row count, and every row's `tx` queue, metadata,
payload, and `RetainedSendEntry` intact. -/
theorem RetainedCheckSourcesReceipt.after_unblocked
    {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsOk (uRowsRef mem))
    {cOld cNew : Cfg} {s s' sOut : UdpState} {q : Udp.Host.RunWithResolution}
    {ups : List Up'} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld cNew s s' q ups n tagged)
    (hUnb : (udpLayer mem).unblocked s' = ok sOut) :
    sOut.send_error = s'.send_error ∧
    sOut.deferred_at = core.num.U64.MAX ∧
    SimConfig mem cNew sOut.source4 sOut.source6 sOut.size4_max sOut.size6_max
      sOut.addresses sOut.send_error sOut.send_error_at ∧
    (uRowsRef mem).count sOut.rows = ok n ∧
    (∀ j, j.val < n.val → ((uRowsRef mem).row sOut.rows j = ok none ↔ (uRowsRef mem).row s'.rows j = ok none)) ∧
    (∀ j sockOut, j.val < n.val → (uRowsRef mem).row sOut.rows j = ok (some sockOut) →
      ∃ sock sock',
        (uRowsRef mem).row s.rows j = ok (some sock) ∧
        (uRowsRef mem).row s'.rows j = ok (some sock') ∧
        (sockOut = sock' ∨ sockOut = { sock' with deferred := false }) ∧
        RetainedRowReceipt mem cOld cNew q.udp ups j sock sock' (pendingAtRow j tagged)) := by
  dsimp only [udpLayer, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal] at hUnb
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked at hUnb
  by_cases hQuiet : s'.deferred_at = core.num.U64.MAX
  · simp [hQuiet] at hUnb
    subst sOut
    refine ⟨rfl, hQuiet, rec.config, rec.count, fun _ _ => Iff.rfl, fun j sockOut hj hRow => ?_⟩
    obtain ⟨sock, hRow0, hrc⟩ := rec.rowSome j sockOut hj hRow
    exact ⟨sock, sockOut, hRow0, hRow, Or.inl rfl, hrc⟩
  · have hbne : (s'.deferred_at != core.num.U64.MAX) = true := bne_iff_ne.mpr hQuiet
    simp only [hbne, ↓reduceIte] at hUnb
    obtain ⟨rows', hcl⟩ := clear_deferred_loop_spec mem hRows n n.val 0#usize s'.rows
      (by simp) (by simp) rec.count
    have hClear : Udp.clear_deferred mem s' = ok { s' with rows := rows', deferred_at := core.num.U64.MAX } := by
      unfold Udp.clear_deferred; simp [rec.count, hcl.loop]
    have hEq := Library.ok_inj (hClear.symm.trans hUnb)
    subst sOut
    refine ⟨rfl, rfl, rec.config, hcl.row_count, fun j hj => ?_, fun j sockOut hj hRow => ?_⟩
    · constructor
      · intro hN
        obtain ⟨o, _, hA⟩ := hRows.law.agree s'.rows j
        cases o with
        | none => exact hA.row
        | some sk =>
          rw [(hcl.after j (Nat.zero_le _) hj).2 sk hA.row] at hN; cases Library.ok_inj hN
      · exact (hcl.after j (Nat.zero_le _) hj).1
    · obtain ⟨o, _, hA⟩ := hRows.law.agree s'.rows j
      cases o with
      | none => rw [(hcl.after j (Nat.zero_le _) hj).1 hA.row] at hRow; cases Library.ok_inj hRow
      | some sock' =>
        have hSkEq := Option.some.inj (Library.ok_inj ((hcl.after j (Nat.zero_le _) hj).2 sock' hA.row |>.symm.trans hRow))
        obtain ⟨sock, hRow0, hrc⟩ := rec.rowSome j sock' hj hA.row
        exact ⟨sock, sock', hRow0, hA.row, Or.inr hSkEq.symm, hrc⟩

end RefreshTransition

section WholeSyncAndMixedLifecycleProjection

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Data witnesses produced by a whole-call `InterfaceOf.sync_sockets_slow`
retained-source refresh. -/
structure RetainedSyncSlowData (TM UM B G C O U P Rows Addr : Type) where
  addrs' : Addr
  uPre : fictionet_layer_udp.Udp UM U P Rows Addr
  uSized : fictionet_layer_udp.Udp UM U P Rows Addr
  uDrained : fictionet_layer_udp.Udp UM U P Rows Addr
  uChecked : fictionet_layer_udp.Udp UM U P Rows Addr
  tMtu : fictionet_layer_tcp.Tcp TM B G C O
  drainEvents : List UdpConfiguredEvent
  qDrained : RunWithConfig
  taggedDrained : List (Usize × Udp.Host.PendingSend)
  preReports : List Ab
  postReports : List Ab
  lvFinal : UdpLiveCfg

/-- All reports drained during `RetainedSyncSlowData`. -/
def RetainedSyncSlowData.reports {TM UM B G C O U P Rows Addr : Type}
    (d : RetainedSyncSlowData TM UM B G C O U P Rows Addr) : List Ab :=
  d.preReports ++ d.postReports

/-- The `retainedUdpForm` suffix appended by `RetainedSyncSlowData`. -/
def RetainedSyncSlowData.addedRetainedEvents {TM UM B G C O U P Rows Addr : Type}
    (d : RetainedSyncSlowData TM UM B G C O U P Rows Addr) : List RetainedUdpEvent :=
  d.drainEvents.map RetainedUdpEvent.configured ++ [.refresh d.lvFinal]

/-- Whole-call `InterfaceOf.sync_sockets_slow` retained-source refresh witness,
unconditional on `QueueSourcesCompatible` (no empty-queue or same-default premise),
carrying both the `RetainedRefreshPreservation` at `uDrained → uChecked` and the
post-`unblocked` readback to the actual returned `ss'.udp.udp`. -/
structure RetainedSyncSlowRefresh
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (s : iface.InterfaceOf R MB) (ss ss' : Socks)
    (l : List UdpConfiguredEvent) (h : List UdpPullHistoryItem)
    (q0 : RunWithConfig)
    (d : RetainedSyncSlowData TM UM B G C O U P Rows Addr) : Prop where
  steps : SyncSocketsSlowSteps tcp udp s ss ss' d.addrs' d.uPre d.uSized d.uDrained d.uChecked d.tMtu
  lvFinalEq : d.lvFinal =
    { s4 := UdpEffect.source4Of s.stack.sources.1 (addressListsOf s.stack.addresses),
      s6 := s.stack.sources.2,
      addrs := addressListsOf s.stack.addresses,
      z4 := s.stack.sizes.1,
      z6 := s.stack.sizes.2 }
  relDrained : UdpConfiguredRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n d.uDrained
    (l ++ d.drainEvents) (h ++ pullHistoryOfReports d.reports) d.qDrained d.taggedDrained
  pendDrained : HasPendingSources udp.fictionet_layer_udpmemoryMemoryInst c₀ d.uDrained d.qDrained
    (ups (projectUdpHistory (h ++ pullHistoryOfReports d.reports))) n d.taggedDrained
    s.stack.sources.1 s.stack.sources.2 (addressListsOf s.stack.addresses)
  pres : RetainedRefreshPreservation udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀
    (cfgWithLive c₀ d.qDrained.live) d.lvFinal d.uDrained d.uChecked
    ((l ++ d.drainEvents).map RetainedUdpEvent.configured)
    (h ++ pullHistoryOfReports d.reports) d.qDrained n d.taggedDrained
  unblockedStep : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked d.uChecked = ok ss'.udp.udp
  checkedQuiet : d.uChecked.send_error = none
  outQuiet : ss'.udp.udp.send_error = none
  slotSound : d.qDrained.res.ReportSlotSound
  survivors : ∀ p ∈ d.qDrained.res.udp.sending, p ∈ q0.res.udp.sending

/-- Unconditional whole-call `InterfaceOf.sync_sockets_slow` source-refresh
theorem from `UdpConfiguredStable` + `StackUdpSourcesValid`: zero
`QueueSourcesCompatible`, zero empty-queue, and zero same-default premise. -/
theorem retained_refresh_of_sync_sockets_slow
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q0 : RunWithConfig} {tagged0 : List (Usize × Udp.Host.PendingSend)}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c₀ facts₀)
    (sources : StackUdpSourcesValid s.stack)
    (stable : UdpConfiguredStable udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h q0 tagged0)
    (returned : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ d, RetainedSyncSlowRefresh tcp udp c₀ facts₀ n s ss ss' l h q0 d := by
  obtain ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, steps⟩ := sync_sockets_slow_factor returned
  have hReads := addresses _ _ _ steps.setAddresses
  have hOk := sources.targetCfgOk stable.body.sim.config.cfg_ok.min_receive_buffer
  obtain ⟨es, qDrained, taggedDrained, preRep, postRep, _, _,
      relDrained, hPendDrained, hRec, _, hChkNone, hSlotDrained, hSub, _, _⟩ :=
    sync_sockets_slow_retained_check_sources_readback storage.metas storage.rows layerFacts.send_facts
      stable.toConfiguredRel (.normal stable.notUnfit stable.body) stable.slotSound hReads hOk steps
  let lvFinal : UdpLiveCfg :=
    { s4 := UdpEffect.source4Of s.stack.sources.1 (addressListsOf s.stack.addresses),
      s6 := s.stack.sources.2,
      addrs := addressListsOf s.stack.addresses,
      z4 := s.stack.sizes.1,
      z6 := s.stack.sizes.2 }
  obtain ⟨hRunRet, hKeptRet⟩ := udpConfiguredForm_lift_retained relDrained.run relDrained.kept
  have hPres : RetainedRefreshPreservation udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀
      (cfgWithLive c₀ qDrained.live) lvFinal uDrained uChecked
      ((l ++ es).map RetainedUdpEvent.configured)
      (h ++ pullHistoryOfReports (preRep ++ postRep)) qDrained n taggedDrained :=
    retained_refresh_of_checkSourcesReceipt hRec hRunRet hKeptRet
  have hPair := steps.unblocked s.stack.turn initControl.holder
  change (do
    let t ← (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked tMtu
    let u ← (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked uChecked
    ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
      s.stack.turn, initControl.holder⟩ : TransportPair TM UM B G C O U P Rows Addr)) = _ at hPair
  obtain ⟨t, _, hPair⟩ := Library.bind_ok_inv hPair
  obtain ⟨u, hUdpUnb, hPair⟩ := Library.bind_ok_inv hPair
  have hSameUdp : u = ss'.udp.udp :=
    congrArg (fun p : TransportPair TM UM B G C O U P Rows Addr => p.second) (Library.ok_inj hPair)
  rw [hSameUdp] at hUdpUnb
  have hOutQuiet : ss'.udp.udp.send_error = none := by
    have hAfter := hRec.after_unblocked (udpRowsOkOfLawful storage.rows) hUdpUnb
    exact hAfter.1.trans hChkNone
  exact ⟨⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, es, qDrained, taggedDrained,
      preRep, postRep, lvFinal⟩,
    ⟨steps, rfl, relDrained, hPendDrained, hPres, hUdpUnb, hChkNone, hOutQuiet, hSlotDrained, hSub⟩⟩

/-- Mixed-lifecycle projection from `RetainedSyncSlowRefresh` back to
`UdpConfiguredStableRel` whenever the refreshed receipt excludes drift and
ordinary source loss (`NoDriftOrLostOnReceipt`, equivalently
`QueueSourcesCompatible`). -/
theorem RetainedSyncSlowRefresh.toConfiguredStable_of_noDriftOrLost
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem} {q0 : RunWithConfig}
    {d : RetainedSyncSlowData TM UM B G C O U P Rows Addr}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (ref : RetainedSyncSlowRefresh tcp udp c₀ facts₀ n s ss ss' l h q0 d)
    (hNo : NoDriftOrLostOnReceipt ref.pres.receipt) :
    UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
      (l ++ d.drainEvents ++ [.configure d.lvFinal])
      (h ++ pullHistoryOfReports d.reports) ∧
    ss'.udp.udp.send_error = none := by
  obtain ⟨relChecked, bodyChecked⟩ :=
    ref.pres.toConfiguredRel_of_noDriftOrLost hNo (Or.inl ref.checkedQuiet)
  obtain ⟨released, hUnbRel, relOut, modeOut, errOut⟩ :=
    relChecked.unblocked_normal_step storage.rows (.normal (Or.inl ref.checkedQuiet) bodyChecked)
      (Or.inl ref.checkedQuiet)
  have hEq : released = ss'.udp.udp := Library.ok_inj (hUnbRel.symm.trans ref.unblockedStep)
  subst released
  have hQuiet : ss'.udp.udp.send_error = none := errOut.trans ref.checkedQuiet
  exact ⟨UdpConfiguredStableRel.of_sync_exit relOut modeOut hQuiet ref.slotSound, hQuiet⟩

/-- Unchanged-source mixed-lifecycle projection: whenever target `s4`, `s6`, and
`addrs` match the pre-check live configuration, `RetainedSyncSlowRefresh`
projects directly into `UdpConfiguredStableRel`. -/
theorem RetainedSyncSlowRefresh.toConfiguredStable_of_same_sources
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem} {q0 : RunWithConfig}
    {d : RetainedSyncSlowData TM UM B G C O U P Rows Addr}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (ref : RetainedSyncSlowRefresh tcp udp c₀ facts₀ n s ss ss' l h q0 d)
    (hS4 : d.lvFinal.s4 = (cfgWithLive c₀ d.qDrained.live).s4)
    (hS6 : d.lvFinal.s6 = (cfgWithLive c₀ d.qDrained.live).s6)
    (hAddrs : d.lvFinal.addrs = (cfgWithLive c₀ d.qDrained.live).addrs) :
    UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
      (l ++ d.drainEvents ++ [.configure d.lvFinal])
      (h ++ pullHistoryOfReports d.reports) ∧
    ss'.udp.udp.send_error = none := by
  have hOkOld : CfgOk (cfgWithLive c₀ d.qDrained.live) := by
    obtain ⟨_, _, _, _, hMode⟩ := ref.pendDrained
    cases hMode with
    | normal _ b => exact b.sim.config.cfg_ok
    | unfit _ _ _ _ _ _ b => exact b.sim.config.cfg_ok
  have hNo := (noDriftOrLost_of_same_sources ref.pres.receipt hOkOld hS4 hS6 hAddrs).1
  exact ref.toConfiguredStable_of_noDriftOrLost storage hNo

/-- Direct `StagedUdpSyncBatchStepWhenSocket` constructor from the retained
source-refresh transition, usable directly by mixed-lifecycle callers once the
per-step refresh receipt excludes drift and ordinary source loss (or on any
unchanged-source step). -/
theorem stagedUdpSyncBatchStepSocket_of_retained_refresh
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {readyPred : Stack R MB → Socks → Prop}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c₀ facts₀)
    (hValid : ∀ {st ss}, readyPred st ss → StackUdpSourcesValid st)
    (hNoDriftOrLost : ∀ {s : iface.InterfaceOf R MB} {ss ss' : Socks}
      {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem} {q0 : RunWithConfig}
      {d : RetainedSyncSlowData TM UM B G C O U P Rows Addr},
      LowerStackReady s.stack → PrefixUdp.socketReady udp ss → readyPred s.stack ss →
      ∀ (ref : RetainedSyncSlowRefresh tcp udp c₀ facts₀ n s ss ss' l h q0 d),
        NoDriftOrLostOnReceipt ref.pres.receipt) :
    StagedUdpSyncBatchStepWhenSocket (R := R) (MB := MB) tcp udp readyPred
      (UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n) := by
  intro s ss ss' history hLow hSock hReady ⟨l, q0, tagged0, stable⟩ returned
  obtain ⟨d, ref⟩ := retained_refresh_of_sync_sockets_slow storage addresses layerFacts
    (hValid hReady) stable returned
  obtain ⟨stable', _⟩ := ref.toConfiguredStable_of_noDriftOrLost storage
    (hNoDriftOrLost hLow hSock hReady ref)
  exact ⟨d.reports, l ++ d.drainEvents ++ [.configure d.lvFinal], stable'⟩

end WholeSyncAndMixedLifecycleProjection

#print axioms RetainedRefreshPreservation.entry_preserved
#print axioms retained_refresh_of_checkSourcesReceipt
#print axioms retained_refresh_of_configured_check_sources
#print axioms RetainedRefreshPreservation.toConfiguredRel_of_noDriftOrLost
#print axioms RetainedRefreshPreservation.toConfiguredRel_of_same_sources
#print axioms RetainedCheckSourcesReceipt.after_unblocked
#print axioms retained_refresh_of_sync_sockets_slow
#print axioms RetainedSyncSlowRefresh.toConfiguredStable_of_noDriftOrLost
#print axioms RetainedSyncSlowRefresh.toConfiguredStable_of_same_sources
#print axioms stagedUdpSyncBatchStepSocket_of_retained_refresh

end StackGlue.Poll
