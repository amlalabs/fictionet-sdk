import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLoop
import StackProofs.Top.Glue.PollUdpColdWildcardArrivalNative
import StackProofs.Top.Glue.PollReceiveUpperEffects
import StackProofs.Top.Glue.PollNativeUnifiedIpAdmitted
import StackProofs.Top.Glue.PollUdpColdWildcardManyArriveNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedMark
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwedFirst
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietHeads
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRunFacts
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncLog
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncRead
import StackProofs.Top.Glue.PollUdpSourceCacheIngress
import FictionetStack.Groups.iface_InterfaceOf_sync_sockets
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Top.Glue.PollPublicUdpLifecycleStorage

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- The clock and interface are prior native values. The generation check
either keeps the exact socket set or runs the real slow configuration sync. -/
theorem public_sync_sockets_of_run
    {ifaceState : iface.InterfaceOf R MB} {before synced : Socks}
    (native : iface.InterfaceOf.sync_sockets tcp udp ifaceState before = ok synced) :
    ∃ needs, facade.needs_config_sync before.config_gen ifaceState.stack.config_gen = ok needs ∧
      (if needs then iface.InterfaceOf.sync_sockets_slow tcp udp ifaceState before else ok before) = ok synced := by
  unfold iface.InterfaceOf.sync_sockets at native
  rw [StackEffect.config_gen_eq, Std.bind_ok] at native
  obtain ⟨needs, tested, done⟩ := Library.bind_ok_inv native
  exact ⟨needs, tested, done⟩

#print axioms public_sync_sockets_of_run
end StackGlue.Poll
