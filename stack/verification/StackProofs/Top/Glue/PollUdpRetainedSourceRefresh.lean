import StackProofs.Top.Glue.PollUdpRetainedSourceModel
import UdpLayer.Top.Form.RetainedLaws
import StackProofs.Top.Glue.PollUdpRetainedReachability
import StackProofs.Top.Glue.PollConfiguredEvolvingUdpSync
import StackProofs.Top.Glue.PollUdpRetainedSyncReceipt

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
    (run : Udp.check_sources mem s = ok s') :
    let cOld := cfgWithLive c₀ q.live
    let lvNew : UdpLiveCfg :=
      { s4 := UdpEffect.source4Of raw4 targetAddrs, s6 := raw6, addrs := targetAddrs,
        z4 := cOld.z4, z6 := cOld.z6 }
    RetainedRefreshPreservation mem c₀ facts₀ cOld lvNew s s'
      (l.map RetainedUdpEvent.configured) h q n tagged := by
  intro cOld lvNew
  have hRec := udp_check_sources_retained_readback hM hRows rel hPend run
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
    (hNo : NoDriftOrLostOnReceipt pres.receipt) :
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
  exact ⟨⟨hRunCfg, hKeptCfg, .synced hBody⟩, hBody⟩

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
    (hOld : QueueSourcesCompatible cOld q.res.udp)
    (hS4 : lvNew.s4 = cOld.s4) (hS6 : lvNew.s6 = cOld.s6) (hAddrs : lvNew.addrs = cOld.addrs) :
    UdpConfiguredRel mem c₀ facts₀ n s' (l ++ [.configure lvNew]) h { q with live := some lvNew } tagged ∧
    UdpSizeNormalBody mem (cfgWithLive c₀ (some lvNew)) s' q.res (ups (projectUdpHistory h)) n tagged := by
  have hNo := (noDriftOrLost_of_same_sources pres.receipt hOld hS4 hS6 hAddrs).1
  exact pres.toConfiguredRel_of_noDriftOrLost hNo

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
      sOut.addresses ∧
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

/-- What one native `sync_sockets_slow` stored and checked on the way: the address list, UDP after
its check of the sources, TCP with the link's MTU, and the settings UDP holds at the end. -/
structure RetainedSyncSlowData (TM UM B G C O U P Rows Addr : Type) where
  addrs' : Addr
  uChecked : fictionet_layer_udp.Udp UM U P Rows Addr
  tMtu : fictionet_layer_tcp.Tcp TM B G C O
  lvFinal : UdpLiveCfg

/-- One native `sync_sockets_slow` from `ss` to `ss'`, for any new sources: the sizes are configured, then
every queued send is checked again at the stack's sources (`pres`). Nothing leaves the queue, nothing is
handed up, and a refusal owed before is owed after. -/
structure RetainedSyncSlowRefresh
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (s : iface.InterfaceOf R MB) (ss ss' : Socks)
    (l : List UdpConfiguredEvent) (h : List UdpPullHistoryItem)
    (q0 : RunWithConfig) (tagged0 : List (Usize × Udp.Host.PendingSend))
    (d : RetainedSyncSlowData TM UM B G C O U P Rows Addr) : Prop where
  steps : SyncSocketsSlowSteps tcp udp s ss ss' d.addrs' d.uChecked d.tMtu
  lvFinalEq : d.lvFinal = udpSyncedLive s.stack (addressListsOf s.stack.addresses)
  before : UdpConfiguredStable udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h q0 tagged0
  after : RetainedUdpBundleState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
    (l.map RetainedUdpEvent.configured ++
      [.configured (.configure (udpSizedLive c₀ q0.live s.stack)), .refresh d.lvFinal]) h
    { q0 with live := some d.lvFinal } tagged0
  pres : RetainedRefreshPreservation udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀
    (cfgWithLive c₀ (udpSizedRun c₀ q0 s.stack).live) d.lvFinal (syncedUdp s ss.udp.udp d.addrs') d.uChecked
    ((l ++ [UdpConfiguredEvent.configure (udpSizedLive c₀ q0.live s.stack)]).map RetainedUdpEvent.configured)
    h (udpSizedRun c₀ q0 s.stack) n tagged0
  unblockedStep : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked d.uChecked = ok ss'.udp.udp
  checkedOwed : d.uChecked.send_error = ss.udp.udp.send_error
  outOwed : ss'.udp.udp.send_error = ss.udp.udp.send_error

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
    (sources : StackUdpSourcesValid s.stack)
    (stable : UdpConfiguredStable udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h q0 tagged0)
    (returned : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ d, RetainedSyncSlowRefresh tcp udp c₀ facts₀ n s ss ss' l h q0 tagged0 d := by
  obtain ⟨addrs', uChecked, tMtu, receipt⟩ := retainedUdpSyncReceipt_of_run addresses returned
  have hOk := sources.targetCfgOk stable.body.config.cfg_ok.min_receive_buffer
  have st := RetainedUdpBundleState.of_configuredStable stable
  obtain ⟨after, owed, _⟩ := st.sync_steps storage receipt.steps receipt.readsAddresses hOk
  obtain ⟨hRec, hChkOwed⟩ :=
    sync_sockets_slow_retained_check_sources_readback storage st receipt.readsAddresses hOk receipt.steps
  obtain ⟨runSized, keptSized⟩ :=
    udpConfiguredForm_configure_step (udpSizedLive c₀ q0.live s.stack) stable.run stable.kept
  obtain ⟨hRunRet, hKeptRet⟩ := udpConfiguredForm_lift_retained runSized keptSized
  have hPres := retained_refresh_of_checkSourcesReceipt (q := udpSizedRun c₀ q0 s.stack) hRec hRunRet hKeptRet
  exact ⟨⟨addrs', uChecked, tMtu, _⟩,
    ⟨receipt.steps, rfl, stable, after, hPres, receipt.udpUnblocked, hChkOwed, owed⟩⟩

/-- Mixed-lifecycle projection from `RetainedSyncSlowRefresh` back to
`UdpConfiguredStableRel` whenever the refreshed receipt excludes drift and
ordinary source loss for the queued sends that fit (`FittingNoDriftOrLostOnReceipt`,
equivalently `FittingQueueSourcesCompatible`). -/
theorem RetainedSyncSlowRefresh.toConfiguredStable_of_noDriftOrLost
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem} {q0 : RunWithConfig}
    {tagged0 : List (Usize × Udp.Host.PendingSend)} {d : RetainedSyncSlowData TM UM B G C O U P Rows Addr}
    (ref : RetainedSyncSlowRefresh tcp udp c₀ facts₀ n s ss ss' l h q0 tagged0 d)
    (hNo : FittingNoDriftOrLostOnReceipt ref.pres.receipt) :
    UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
      (l ++ [.configure (udpSizedLive c₀ q0.live s.stack)] ++ [.configure d.lvFinal]) h ∧
    ss'.udp.udp.send_error = ss.udp.udp.send_error := by
  exact ⟨⟨_, _, .of_synced ref.after
    ((ref.pres.receipt.fittingQueueSourcesCompatible_iff_no_drift_or_lost).mpr hNo).suit⟩, ref.outOwed⟩

/-- Unchanged-source mixed-lifecycle projection: whenever target `s4`, `s6`, and
`addrs` match the pre-check live configuration, and every queued send that fits the new
sizes fitted the old ones, `RetainedSyncSlowRefresh` projects directly into
`UdpConfiguredStableRel`. -/
theorem RetainedSyncSlowRefresh.toConfiguredStable_of_same_sources
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem} {q0 : RunWithConfig}
    {tagged0 : List (Usize × Udp.Host.PendingSend)} {d : RetainedSyncSlowData TM UM B G C O U P Rows Addr}
    (ref : RetainedSyncSlowRefresh tcp udp c₀ facts₀ n s ss ss' l h q0 tagged0 d)
    (hS4 : d.lvFinal.s4 = (cfgWithLive c₀ q0.live).s4)
    (hS6 : d.lvFinal.s6 = (cfgWithLive c₀ q0.live).s6)
    (hAddrs : d.lvFinal.addrs = (cfgWithLive c₀ q0.live).addrs)
    (hFits : ∀ p ∈ q0.res.udp.sending,
      Udp.Host.SendFits (sendFactsOf (cfgWithLive c₀ (some d.lvFinal)) [] [] p.req) p.req →
      Udp.Host.SendFits (sendFactsOf (cfgWithLive c₀ q0.live) [] [] p.req) p.req) :
    UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
      (l ++ [.configure (udpSizedLive c₀ q0.live s.stack)] ++ [.configure d.lvFinal]) h ∧
    ss'.udp.udp.send_error = ss.udp.udp.send_error := by
  have hosts : hostAddressesOf (cfgWithLive c₀ (some d.lvFinal)) = hostAddressesOf (cfgWithLive c₀ q0.live) :=
    hostAddressesOf_congr hS4 hS6 hAddrs
  exact ⟨⟨_, _, .of_synced ref.after
    (ref.before.fitting_compatible hS4 hS6 (fun _ held => hosts ▸ held) hFits).suit⟩, ref.outOwed⟩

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
    (hValid : ∀ {st ss}, readyPred st ss → StackUdpSourcesValid st)
    (hNoDriftOrLost : ∀ {s : iface.InterfaceOf R MB} {ss ss' : Socks}
      {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem} {q0 : RunWithConfig}
      {tagged0 : List (Usize × Udp.Host.PendingSend)} {d : RetainedSyncSlowData TM UM B G C O U P Rows Addr},
      LowerStackReady s.stack → PrefixUdp.socketReady udp ss → readyPred s.stack ss →
      ∀ (ref : RetainedSyncSlowRefresh tcp udp c₀ facts₀ n s ss ss' l h q0 tagged0 d),
        FittingNoDriftOrLostOnReceipt ref.pres.receipt) :
    StagedUdpSyncBatchStepWhenSocket (R := R) (MB := MB) tcp udp readyPred
      (UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n) := by
  intro s ss ss' history hLow hSock hReady ⟨l, q0, tagged0, stable⟩ returned
  obtain ⟨d, ref⟩ := retained_refresh_of_sync_sockets_slow storage addresses
    (hValid hReady) stable returned
  obtain ⟨stable', _⟩ := ref.toConfiguredStable_of_noDriftOrLost
    (hNoDriftOrLost hLow hSock hReady ref)
  exact ⟨_, stable'⟩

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
