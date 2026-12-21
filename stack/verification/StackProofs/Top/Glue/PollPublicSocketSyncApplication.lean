import StackProofs.Top.Glue.PollPublicSocketSyncApplicationBranch

/-! # A public `sync_sockets` from any reached socket set -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- With nothing owed on entry the first drain makes no pull, so it takes nothing. -/
private theorem drains_nothing {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {addrs' : Addr}
    {uPre uSized uDrained uChecked : Udp UM U P Rows Addr} {tMtu : fictionet_layer_tcp.Tcp TM B G C O}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {pre : List ColdWildcardManyDrop} {postReports : List Ab}
    (receipt : RetainedUdpSyncReportReceipt tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu
      ((coldWildcardOwed ss.udp.udp refusal ++ coldWildcardDropReports pre).map Prod.fst) postReports)
    (free : ss.udp.udp.send_error = none) : pre = [] := by
  have none_ : ((coldWildcardOwed ss.udp.udp refusal ++ coldWildcardDropReports pre).map Prod.fst) = [] := by
    generalize (coldWildcardOwed ss.udp.udp refusal ++ coldWildcardDropReports pre).map Prod.fst = reports at receipt
    cases receipt.preDrain with
    | done _ => rfl
    | unfit pending _ _ _ => rw [free] at pending; cases pending
    | ipRefusal pending _ _ _ => rw [free] at pending; cases pending
  cases pre with
  | nil => rfl
  | cons _ _ => simp [coldWildcardDropReports] at none_

/-- The UDP sockets a slow sync returned, from its table. -/
private theorem udp_done {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {drops : List ColdWildcardManyDrop}
    (ret : SyncSocketsSlowReturn tcp udp s ss ss')
    (table : UdpSyncedTable udp.fictionet_layer_udpmemoryMemoryInst (udpSyncLive s.stack) drops
      ss.udp.udp ss'.udp.udp) : PublicSyncUdp udp s ss.udp ss'.udp :=
  ⟨congrArg (·.udp) ret.fields, ret.noted, table.fields, table.addresses, ret.payload4, ret.payload6⟩

/-- The call while wildcards may wait for lookups, with no premise on what the
sockets owe or wait for. -/
theorem PublicSyncCall.resolving {before after : State} {history : ColdWildcardResolvingHistory}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (tcpRows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (addresses : UdpAddressesLawful udp) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (sources : StackUdpSourcesValid before.ifaceState.stack)
    (call : PublicSyncCall tcp udp before after) (initial : history.At udp c₀ facts₀ n before.sockets) :
    ∃ final reports, PublicSyncResolving tcp udp c₀ facts₀ n history before after final reports ∧
      final.At udp c₀ facts₀ n after.sockets := by
  obtain ⟨needs, branch⟩ := call.branch tcpRows
  cases branch with
  | fast tested generation unchanged =>
    exact ⟨history, [], .fast (.fast tested generation unchanged), by rw [unchanged]; exact initial⟩
  | slow tested generation ran whole fields installed tcpDone =>
    obtain ⟨pre, post, esPre, esPost, oldAddrs, synced⟩ :=
      coldWildcardResolving_sync_sockets_slow storage addresses hSendFacts sources initial ran
    obtain ⟨_, _, _, _, _, _, _, _, receipt, _⟩ := synced.stages
    exact ⟨_, _, .slow (.slow tested generation ran whole fields installed tcpDone)
      (udp_done synced.ret synced.table) synced (drains_nothing receipt), synced.at_⟩

/-- The call from the ordinary stage, or the one that owes a SEND error. -/
theorem PublicSyncCall.ordinary {before after : State} {history : ColdWildcardEgressHistory}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (tcpRows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (addresses : UdpAddressesLawful udp) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (sources : StackUdpSourcesValid before.ifaceState.stack)
    (call : PublicSyncCall tcp udp before after) (initial : history.At udp c₀ facts₀ n before.sockets) :
    ∃ final reports, PublicSyncOrdinary tcp udp c₀ facts₀ n history before after final reports ∧
      final.At udp c₀ facts₀ n after.sockets := by
  obtain ⟨needs, branch⟩ := call.branch tcpRows
  cases branch with
  | fast tested generation unchanged =>
    exact ⟨history, [], .fast (.fast tested generation unchanged), by rw [unchanged]; exact initial⟩
  | slow tested generation ran whole fields installed tcpDone =>
    obtain ⟨count, rel⟩ := initial
    obtain ⟨q, tagged, st⟩ := rel.elim (fun ⟨q, tagged, st⟩ => ⟨q, tagged, st.toOwing⟩) id
    have phases : before.sockets.udp.udp.send_error = none →
        ∀ t ∈ history.tracked.map ColdWildcardTracked.settled, t.phase = .unchecked ∨ t.phase = .syncedHeld := by
      intro _ t member
      obtain ⟨old, here, rfl⟩ := List.mem_map.mp member
      have permitted := st.body.queuedPhase old here
      cases ph : old.phase with
      | unchecked => exact .inl (by simp [ColdWildcardTracked.settled, ph])
      | syncedHeld | prepared => exact .inr (by simp [ColdWildcardTracked.settled, ph])
      | pendingUnsentRefusal => simp [ColdWildcardTracked.QueuedPhase, ph] at permitted
    obtain ⟨pre, post, esPre, esPost, oldAddrs, synced, failed⟩ :=
      coldWildcardManyOwing_sync_sockets_slow (wcLog := history.events.wildcards) storage addresses hSendFacts
        sources phases { st with body := st.body.settled } ran
    obtain ⟨_, _, _, _, _, _, _, _, receipt, _⟩ := synced.stages
    exact ⟨_, _, .slow (.slow tested generation ran whole fields installed tcpDone)
      (udp_done synced.ret synced.table) synced (drains_nothing receipt) failed st.body.ordered,
      (congrArg (·.udp.count) synced.ret.fields).trans count, .inl synced.rel⟩

/-- The extension form, for a trace that goes on from the returned sockets. -/
theorem PublicSyncResolving.reaches {before after : State} {history final : ColdWildcardResolvingHistory}
    {reports : List (Ab × Option ColdWildcardOccurrence)}
    (done : PublicSyncResolving tcp udp c₀ facts₀ n history before after final reports)
    (at_ : final.At udp c₀ facts₀ n after.sockets) : history.Reaches udp c₀ facts₀ n after.sockets := by
  cases done with
  | fast _ => exact ⟨history, .empty, [], at_, (ColdWildcardEgressEvents.append_empty _).symm, (List.append_nil _).symm⟩
  | slow _ _ _ _ => exact ⟨_, _, _, at_, rfl, rfl⟩

theorem PublicSyncOrdinary.reaches {before after : State} {history final : ColdWildcardEgressHistory}
    {reports : List (Ab × Option ColdWildcardOccurrence)}
    (done : PublicSyncOrdinary tcp udp c₀ facts₀ n history before after final reports)
    (at_ : final.At udp c₀ facts₀ n after.sockets) : history.Reaches udp c₀ facts₀ n after.sockets := by
  cases done with
  | fast _ => exact history.reaches_self at_
  | slow _ _ _ _ _ => exact ⟨_, _, at_, rfl⟩

#print axioms PublicSyncCall.resolving
#print axioms PublicSyncCall.ordinary
#print axioms PublicSyncResolving.reaches
#print axioms PublicSyncOrdinary.reaches

end StackGlue.Poll
