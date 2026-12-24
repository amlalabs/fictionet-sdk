import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore
import StackProofs.Top.Glue.PollEntrySocketSyncReplay
import StackProofs.Top.Glue.PollUdpRetainedBundleCheck
import StackProofs.Top.Glue.PollUdpSyncSettings

/-! Whole-call
`InterfaceOf.sync_sockets_slow` preservation on `RetainedUdpBundleRel`, and
`StagedUdpSyncBatchStepWhen` / `StagedUdpSyncBatchStepWhenSocket` discharges
with no premise on what is queued, its sources or its sizes (both syncs of a
poll, and bootstrap). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedLiveBundleSync

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- One returning native slow socket sync, as the calls on UDP it makes and what they read. The
sync hands up no report: a SEND error owed before it is owed after it, and a datagram that no
longer fits stays queued until a pull reaches it. -/
structure RetainedUdpSyncReceipt
    {R MB : Usize} {TM TE UE B G C O : Type}
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : iface.InterfaceOf R MB) (ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    (addrs' : Addr) (uChecked : UdpState) (tMtu : fictionet_layer_tcp.Tcp TM B G C O) : Prop where
  ran : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss'
  steps : SyncSocketsSlowSteps tcp udp s ss ss' addrs' uChecked tMtu
  readsAddresses : UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst
    addrs' (addressListsOf s.stack.addresses)
  udpUnblocked : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked uChecked = ok ss'.udp.udp

/-- UDP after a sync is what its `unblocked` leaves of the layer whose sources were checked. -/
theorem SyncSocketsSlowSteps.udp_unblocked
    {R MB : Usize} {TM TE UE B G C O : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {addrs' : Addr} {uChecked : UdpState} {tMtu : fictionet_layer_tcp.Tcp TM B G C O}
    (steps : SyncSocketsSlowSteps tcp udp s ss ss' addrs' uChecked tMtu) :
    (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked uChecked = ok ss'.udp.udp := by
  have pair := steps.unblocked s.stack.turn initControl.holder
  change (do
    let t ← (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked tMtu
    let u ← (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked uChecked
    ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
      s.stack.turn, initControl.holder⟩ : TransportPair TM UM B G C O U P Rows Addr)) = _ at pair
  obtain ⟨_, _, pair⟩ := Library.bind_ok_inv pair
  obtain ⟨u, udpUnblocked, pair⟩ := Library.bind_ok_inv pair
  obtain rfl : u = ss'.udp.udp :=
    congrArg (fun p : TransportPair TM UM B G C O U P Rows Addr => p.second) (Library.ok_inj pair)
  exact udpUnblocked

/-- Every returning slow sync has such a receipt. -/
theorem retainedUdpSyncReceipt_of_run
    {R MB : Usize} {TM TE UE B G C O : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (addresses : UdpAddressesLawful udp)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ addrs' uChecked tMtu, RetainedUdpSyncReceipt tcp udp s ss ss' addrs' uChecked tMtu :=
  let ⟨addrs', uChecked, tMtu, steps⟩ := sync_sockets_slow_factor run
  ⟨addrs', uChecked, tMtu, run, steps, addresses _ _ _ steps.setAddresses, steps.udp_unblocked⟩

/-- The calls of one sync on the retained state, for the address lists `targetAddrs` the layer reads:
the sizes and then the sources and addresses are configured. Every datagram queued before is queued
after it, the history stays, and a SEND error owed before is still owed. -/
theorem RetainedUdpBundleState.sync_steps
    {R MB : Usize} {TM TE UE B G C O : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {addrs' : Addr} {uChecked : UdpState} {tMtu : fictionet_layer_tcp.Tcp TM B G C O}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)} {targetAddrs : UdpEffect.AddressLists}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (st : RetainedUdpBundleState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h q tagged)
    (steps : SyncSocketsSlowSteps tcp udp s ss ss' addrs' uChecked tMtu)
    (reads : UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst addrs' targetAddrs)
    (valid : CfgOk { cfgWithLive c₀ q.live with
      s4 := UdpEffect.source4Of s.stack.sources.1 targetAddrs, s6 := s.stack.sources.2, addrs := targetAddrs }) :
    let es : List RetainedUdpEvent :=
      [.configured (.configure (udpSizedLive c₀ q.live s.stack)), .refresh (udpSyncedLive s.stack targetAddrs)]
    let q' : RunWithConfig := { q with live := some (udpSyncedLive s.stack targetAddrs) }
    RetainedUdpBundleState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp (l ++ es) h q' tagged ∧
      ss'.udp.udp.send_error = ss.udp.udp.send_error ∧
      Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' := by
  intro es q'
  obtain ⟨relSrc, hPendSrc⟩ := st.toSyncRel.set_sources_pending st.body reads valid
  obtain ⟨relSized, hPendSized⟩ := relSrc.set_sizes_step s.stack.sizes.1 s.stack.sizes.2
  obtain ⟨hRunChk, hKeptChk, bodyChk, hErrChk⟩ :=
    relSized.check_sources_pending_step storage.metas storage.rows (hPendSized _ _ _ hPendSrc) steps.checkSources
  have stChk := RetainedUdpBundleState.mk hRunChk hKeptChk bodyChk st.slotSound
  obtain ⟨released, unblock, stRel, errRel⟩ := stChk.unblocked_step (udpRowsOkOfLawful storage.rows)
  obtain rfl : released = ss'.udp.udp := Library.ok_inj (unblock.symm.trans steps.udp_unblocked)
  rw [List.append_assoc] at stRel
  have sized : Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀)
      [.configured (.configure (udpSizedLive c₀ q.live s.stack))]
      { q with live := some (udpSizedLive c₀ q.live s.stack) } :=
    Rfc.Runs.snoc (init := (· = q)) (step := RetainedUdpEvent.step facts₀ c₀) (log := []) (q := q) (.nil rfl) rfl
  exact ⟨stRel, errRel.trans hErrChk, sized.snoc rfl⟩

/-- A slow socket sync keeps the retained relation and its pull history, and shows the native
calls it made. Every datagram queued before it is queued after it, at any sources and any
sizes. -/
theorem retainedUdpBundleRel_sync_sockets_slow_receipt
    {R MB : Usize} {TM TE UE B G C O : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (sources : StackUdpSourcesValid s.stack)
    (st : RetainedUdpBundleState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h q tagged)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ addrs' uChecked tMtu,
      RetainedUdpSyncReceipt tcp udp s ss ss' addrs' uChecked tMtu ∧
      let lvNew := udpSyncedLive s.stack (addressListsOf s.stack.addresses)
      RetainedUdpBundleState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
        (l ++ [.configured (.configure (udpSizedLive c₀ q.live s.stack)), .refresh lvNew]) h
        { q with live := some lvNew } tagged ∧
      ss'.udp.udp.send_error = ss.udp.udp.send_error ∧
      Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀)
        [.configured (.configure (udpSizedLive c₀ q.live s.stack)), .refresh lvNew] { q with live := some lvNew } := by
  obtain ⟨addrs', uChecked, tMtu, receipt⟩ := retainedUdpSyncReceipt_of_run addresses run
  exact ⟨addrs', uChecked, tMtu, receipt,
    st.sync_steps storage receipt.steps receipt.readsAddresses
      (sources.targetCfgOk st.body.config.cfg_ok.min_receive_buffer)⟩

/-- **Whole-call `InterfaceOf.sync_sockets_slow` preservation on `RetainedUdpBundleRel`**, with
no premise on the queued datagrams: the pull history is the one before the sync, and a SEND
error owed before is still owed. -/
theorem retainedUdpBundleRel_sync_sockets_slow
    {R MB : Usize} {TM TE UE B G C O : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (sources : StackUdpSourcesValid s.stack)
    (rel : RetainedUdpBundleRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ es, RetainedUdpBundleRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp (l ++ es) h ∧
      ss'.udp.udp.send_error = ss.udp.udp.send_error := by
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨_, _, _, _, st', owed, _⟩ := retainedUdpBundleRel_sync_sockets_slow_receipt storage addresses sources st run
  exact ⟨_, ⟨_, tagged, st'⟩, owed⟩

/-- **Unconditional `StagedUdpSyncBatchStepWhen` discharge** over
`RetainedUdpBundleRel`: needs only `StackUdpSourcesValid`. -/
theorem stagedUdpSyncBatchStep_of_retained
    {R MB : Usize} {TM TE UE B G C O : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp) :
    StagedUdpSyncBatchStepWhen (R := R) (MB := MB) tcp udp StackUdpSourcesValid
      (RetainedUdpBundleRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n) := by
  intro s ss ss' history _ _ sources ⟨log, rel⟩ ran
  obtain ⟨es, rel', _⟩ := retainedUdpBundleRel_sync_sockets_slow storage addresses sources rel ran
  exact ⟨log ++ es, rel'⟩

/-- The sync step of a poll over the retained relation, for any predicate on the sockets. It
asks nothing of what is queued: a datagram that does not fit, or whose source the settings no
longer give, stays queued with the source it had, and is refused at its turn. -/
theorem stagedUdpSyncBatchStepWhenSocket_of_retained_pred
    {R MB : Usize} {TM TE UE B G C O : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (socketPred : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr → Prop) :
    StagedUdpSyncBatchStepWhenSocket (R := R) (MB := MB) tcp udp
      (fun st ss => StackUdpSourcesValid st ∧ socketPred ss)
      (RetainedUdpBundleRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n) := by
  intro s ss ss' history lower socket held related ran
  exact stagedUdpSyncBatchStep_of_retained storage addresses lower socket held.1 related ran

end RetainedLiveBundleSync

#print axioms RetainedUdpBundleState.sync_steps
#print axioms retainedUdpBundleRel_sync_sockets_slow_receipt
#print axioms retainedUdpBundleRel_sync_sockets_slow
#print axioms stagedUdpSyncBatchStep_of_retained
#print axioms stagedUdpSyncBatchStepWhenSocket_of_retained_pred

end StackGlue.Poll
