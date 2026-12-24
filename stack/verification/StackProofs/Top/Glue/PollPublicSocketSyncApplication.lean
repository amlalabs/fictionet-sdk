import StackProofs.Top.Glue.PollPublicSocketSyncApplicationBranch
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSync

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

/-- The UDP sockets a slow sync returned, from its table. -/
private theorem ColdWildcardManySyncRead.udp_done {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {oldAddrs : UdpEffect.AddressLists}
    (read : ColdWildcardManySyncRead tcp udp s ss ss' oldAddrs) : PublicSyncUdp udp s ss.udp ss'.udp :=
  ⟨congrArg (·.udp) read.ret.fields, read.table.fields, read.table.addresses, read.ret.payload4, read.ret.payload6⟩

/-- The call while wildcards may wait for lookups, with no premise on what the
sockets owe or wait for. -/
theorem PublicSyncCall.resolving {before after : State} {history : ColdWildcardResolvingHistory}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (tcpRows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (addresses : UdpAddressesLawful udp)
    (sources : StackUdpSourcesValid before.ifaceState.stack)
    (call : PublicSyncCall tcp udp before after) (initial : history.At udp c₀ facts₀ n before.sockets) :
    ∃ final, PublicSyncResolving tcp udp c₀ facts₀ n history before after final ∧
      final.At udp c₀ facts₀ n after.sockets := by
  obtain ⟨needs, branch⟩ := call.branch tcpRows
  cases branch with
  | fast tested generation unchanged =>
    exact ⟨history, .fast (.fast tested generation unchanged), by rw [unchanged]; exact initial⟩
  | slow tested generation ran whole fields installed tcpDone =>
    obtain ⟨_, synced⟩ := coldWildcardResolving_sync_sockets_slow storage addresses sources initial ran
    exact ⟨_, .slow (.slow tested generation ran whole fields installed tcpDone)
      synced.toColdWildcardManySyncRead.udp_done synced, synced.at_⟩

/-- The call from the ordinary stage, or the one that owes a SEND error. -/
theorem PublicSyncCall.ordinary {before after : State} {history : ColdWildcardEgressHistory}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (tcpRows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (addresses : UdpAddressesLawful udp)
    (sources : StackUdpSourcesValid before.ifaceState.stack)
    (call : PublicSyncCall tcp udp before after) (initial : history.At udp c₀ facts₀ n before.sockets) :
    ∃ final, PublicSyncOrdinary tcp udp history before after final ∧
      final.At udp c₀ facts₀ n after.sockets := by
  obtain ⟨needs, branch⟩ := call.branch tcpRows
  cases branch with
  | fast tested generation unchanged =>
    exact ⟨history, .fast (.fast tested generation unchanged), by rw [unchanged]; exact initial⟩
  | slow tested generation ran whole fields installed tcpDone =>
    obtain ⟨count, rel⟩ := initial
    obtain ⟨q, tagged, st⟩ := rel.elim (fun ⟨q, tagged, st⟩ => ⟨q, tagged, st.toOwing⟩) id
    obtain ⟨_, read, after_⟩ := coldWildcardManyOwing_sync_sockets_slow storage addresses sources st ran
    exact ⟨_, .slow (.slow tested generation ran whole fields installed tcpDone) read.udp_done read,
      (congrArg (·.udp.count) read.ret.fields).trans count, .inr ⟨_, _, by
        simpa only [ColdWildcardEgressHistory.next, ColdWildcardEgressEvents.append, List.append_nil] using after_⟩⟩

/-- The extension form, for a trace that goes on from the returned sockets. -/
theorem PublicSyncResolving.reaches {before after : State} {history final : ColdWildcardResolvingHistory}
    (done : PublicSyncResolving tcp udp c₀ facts₀ n history before after final)
    (at_ : final.At udp c₀ facts₀ n after.sockets) : history.Reaches udp c₀ facts₀ n after.sockets := by
  cases done with
  | fast _ => exact ⟨history, .empty, [], at_, (ColdWildcardEgressEvents.append_empty _).symm, (List.append_nil _).symm⟩
  | slow _ _ _ => exact ⟨_, _, _, at_, rfl, rfl⟩

theorem PublicSyncOrdinary.reaches {before after : State} {history final : ColdWildcardEgressHistory}
    (done : PublicSyncOrdinary tcp udp history before after final)
    (at_ : final.At udp c₀ facts₀ n after.sockets) : history.Reaches udp c₀ facts₀ n after.sockets := by
  cases done with
  | fast _ => exact history.reaches_self at_
  | slow _ _ _ => exact ⟨_, _, at_, rfl⟩

#print axioms PublicSyncCall.resolving
#print axioms PublicSyncCall.ordinary
#print axioms PublicSyncResolving.reaches
#print axioms PublicSyncOrdinary.reaches

end StackGlue.Poll
