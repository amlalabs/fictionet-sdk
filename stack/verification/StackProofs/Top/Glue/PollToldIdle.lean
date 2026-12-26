import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Glue.PollStandardOwnedSocketConstructor
import StackProofs.Top.Glue.PollToldSockets

/-! # The word of new addresses gives owned sockets that have nothing to do no work -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

theorem OwnedTcpIdle.told {R MB : Usize} {s next : iface.InterfaceOf R MB} {ss told : AppVecSockets}
    {cidrs : Slice fictionet_layer_ip.given.GivenCidr} {answer : Bool} (idle : OwnedTcpIdle ss.tcp.host)
    (ran : iface.InterfaceOf.set_ip_addrs vecTcpSocketsMemory (vecUdpSocketsMemory .Off) s cidrs ss =
      ok (answer, next, told)) :
    OwnedTcpIdle told.tcp.host ∧ told.udp.count = ss.udp.count := by
  obtain ⟨-, ⟨-, rfl⟩ | ⟨-, syncs⟩⟩ := StackEffect.set_ip_addrs_ran ran
  · exact ⟨idle, rfl⟩
  · obtain ⟨needs, -, sync⟩ := public_sync_sockets_of_run syncs
    cases needs with
    | false => cases Library.ok_inj sync; exact ⟨idle, rfl⟩
    | true =>
      obtain ⟨_, clears, tcp, ⟨_, udp⟩, -⟩ := sync_writes sync
      cases Library.ok_inj ((tcp_unblocked_idle
        (host := { ss.tcp.host with device_mtu := next.cx.device_ip_mtu }) idle.deferred).symm.trans clears)
      rw [tcp, udp]
      exact ⟨{ idle with }, rfl⟩

#print axioms OwnedTcpIdle.told

end StackGlue.Poll
