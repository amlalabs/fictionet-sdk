import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRun
import StackProofs.Top.Glue.PollUdpColdWildcardManySync

/-! # Native `InterfaceOf.sync_sockets_slow` entered while a SEND error is owed

The call from `ColdWildcardManyOwingState`, in which failed ordinary heads may be
queued behind a taken `send_error` slot. The sync hands nothing up: the error is
still owed after it, and each failed head is still queued with its wait
(`ColdWildcardManySyncRead.waits`). The pulls report them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManySyncOwing

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

/-- Native `sync_sockets_slow` from the owing state to itself, with the same tagged
entries and the same refusal owed. -/
theorem coldWildcardManyOwing_sync_sockets_slow
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (sources : StackUdpSourcesValid s.stack)
    (st : ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
      ss.udp.udp l h q tagged tracked refusal)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ oldAddrs, ColdWildcardManySyncRead tcp udp s ss ss' oldAddrs ∧
      ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
        (l ++ udpSyncEvents s.stack ss.udp.udp oldAddrs) h
        { q with live := some (udpSyncLive s.stack) } tagged
        (coldWildcardSynced (udpSyncLive s.stack) tracked) refusal := by
  have read := coldWildcardManySyncRead_of_run storage addresses st.body.count st.body.config.addresses run
  exact ⟨_, read, read.owing storage sources st⟩

/-- With nothing tracked and no SEND error owed the result is the ordinary retained
relation. An error owed may be the refusal of a wildcard that left its queue
earlier, and it is still owed after the sync. -/
theorem coldWildcardManyOwing_sync_sockets_slow_none
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (sources : StackUdpSourcesValid s.stack)
    (st : ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
      ss.udp.udp l h q tagged [] refusal)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ oldAddrs, ColdWildcardManySyncRead tcp udp s ss ss' oldAddrs ∧
      ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
        (l ++ udpSyncEvents s.stack ss.udp.udp oldAddrs) h
        { q with live := some (udpSyncLive s.stack) } tagged [] refusal ∧
      (ss.udp.udp.send_error = none →
        RetainedUdpBundleRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
          (l ++ udpSyncEvents s.stack ss.udp.udp oldAddrs) h) := by
  obtain ⟨oldAddrs, read, after⟩ := coldWildcardManyOwing_sync_sockets_slow storage addresses sources st run
  refine ⟨oldAddrs, read, after, fun free => ?_⟩
  have free' : ss'.udp.udp.send_error = none := by rw [read.table.fields]; exact free
  obtain rfl := after.refusal_none free'
  exact coldWildcardMany_nil_iff (wcLog := []).mp
    ⟨_, _, after.run, after.kept, after.body, after.slotSound free'⟩

/-- The same wildcard queued twice in one row, at `p` and at `p'`: both copies stay,
each at its own index, with the phase the check wrote. -/
theorem coldWildcardManyOwing_sync_sockets_slow_repeated
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {p p' : Nat} {phase phase' : ColdWildcardPhase}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (sources : StackUdpSourcesValid s.stack)
    (st : ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
      ss.udp.udp l h q tagged [⟨occ, p, phase⟩, ⟨occ, p', phase'⟩] refusal)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    let after : ColdWildcardPhase :=
      if coldWildcardFallbackOk occ.family (udpSyncLive s.stack).s4 (udpSyncLive s.stack).s6
      then .syncedHeld else .unchecked
    p < p' ∧ ∃ oldAddrs, ColdWildcardManySyncRead tcp udp s ss ss' oldAddrs ∧
      ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
        (l ++ udpSyncEvents s.stack ss.udp.udp oldAddrs) h
        { q with live := some (udpSyncLive s.stack) } tagged [⟨occ, p, after⟩, ⟨occ, p', after⟩] refusal :=
  ⟨(List.pairwise_cons.mp st.body.ordered).1 _ (List.mem_singleton.mpr rfl) rfl,
    coldWildcardManyOwing_sync_sockets_slow storage addresses sources st run⟩

end ColdWildcardManySyncOwing

#print axioms coldWildcardManyOwing_sync_sockets_slow
#print axioms coldWildcardManyOwing_sync_sockets_slow_none
#print axioms coldWildcardManyOwing_sync_sockets_slow_repeated

end StackGlue.Poll
