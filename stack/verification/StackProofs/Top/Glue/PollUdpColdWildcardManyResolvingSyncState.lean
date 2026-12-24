import StackProofs.Top.Glue.PollUdpColdWildcardManySync
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOutcome

/-! # Native `sync_sockets_slow` while cold wildcards wait for lookups: the statement

Nothing leaves a queue. A row waits for the lookup it waited for before the sync,
its token included. A wildcard whose lookup has failed stays at the front of its
row, and its pull refuses it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- What one native `sync_sockets_slow` from `ss` returned in `ss'`, and the history
after it. The pull history, the refusal owed, the lookups and their log are the
ones before the sync. -/
structure ColdWildcardResolvingSynced
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : iface.InterfaceOf R MB) (ss ss' : Sockets)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (history : ColdWildcardResolvingHistory)
    (oldAddrs : UdpEffect.AddressLists) : Prop
    extends ColdWildcardManySyncRead tcp udp s ss ss' oldAddrs where
  at_ : (history.next
    ⟨udpSyncEvents s.stack ss.udp.udp oldAddrs, [],
      coldWildcardSyncEvents (udpSyncLive s.stack) history.base.tracked⟩
    (coldWildcardSynced (udpSyncLive s.stack) history.base.tracked) history.base.refusal
    history.lookups []).At udp c₀ facts₀ n ss'

end StackGlue.Poll
