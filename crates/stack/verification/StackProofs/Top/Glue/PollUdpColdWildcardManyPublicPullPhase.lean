import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLoop
import StackProofs.Top.Glue.PollUdpColdWildcardManyOwingIngress
import StackProofs.Top.Glue.PollConfiguredEvolvingUdpSync
import StackProofs.Top.Glue.PollEgressUdpLive
import StackProofs.Top.Glue.PollEntryMaintenance
import StackProofs.Top.Glue.PollEntryLiveArrive
import StackProofs.Top.Glue.PollEntrySync
import StackProofs.Top.Glue.PollPublicRun
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncOwing
import StackProofs.Top.Glue.PollUdpColdWildcardPublicPullPhase
import StackProofs.Top.Glue.PollUdpSourceCacheIngress

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Memory" => udp.fictionet_layer_udpmemoryMemoryInst

variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- Native slow sync from either indexed stage. A report owed before it is owed after it. -/
theorem coldWildcardMany_sync_sockets_of_run
    (storage : UdpStorageLaws Memory) (addresses : UdpAddressesLawful udp)
    {final : iface.InterfaceOf R MB} {before after : Socks} {history : ColdWildcardEgressHistory}
    (valid : StackUdpSourcesValid final.stack)
    (initial : history.At udp c₀ facts₀ n before)
    (native : iface.InterfaceOf.sync_sockets_slow tcp udp final before = ok after) :
    history.Reaches udp c₀ facts₀ n after := by
  obtain ⟨count, rel⟩ := initial
  rcases rel with rel | ⟨q, tagged, st⟩
  · obtain ⟨oldAddrs, sync⟩ := coldWildcardMany_sync_sockets_slow storage addresses valid rel native
    exact ⟨⟨history.events.append ⟨udpSyncEvents final.stack before.udp.udp oldAddrs, [], _⟩, _, _⟩, _,
      ⟨(congrArg (·.udp.count) sync.ret.fields).trans count,
        Or.inl (by simpa only [ColdWildcardEgressEvents.append, List.append_nil] using sync.rel)⟩, rfl⟩
  · obtain ⟨oldAddrs, read, owing⟩ := coldWildcardManyOwing_sync_sockets_slow storage addresses valid st native
    exact ⟨⟨history.events.append ⟨udpSyncEvents final.stack before.udp.udp oldAddrs, [],
        coldWildcardSyncEvents (udpSyncLive final.stack) history.tracked⟩, _, _⟩, _,
      ⟨(congrArg (·.udp.count) read.ret.fields).trans count,
        Or.inr ⟨_, _, by simpa only [ColdWildcardEgressEvents.append, List.append_nil] using owing⟩⟩, rfl⟩

#print axioms coldWildcardMany_sync_sockets_of_run
end StackGlue.Poll
