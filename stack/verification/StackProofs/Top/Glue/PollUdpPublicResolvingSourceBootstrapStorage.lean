import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapPermit
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEnd
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapSend

/-! # The bootstrap permission on owned and on borrowed memory

The storage laws hold of both, so the theorems need no premise about storage there. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpEffect Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type}

/-- The fixed address list always reads. -/
theorem udpAddresses_read_owned (boot : Bootstrap) (addresses : UdpAddresses) :
    ∃ a, ReadsAs (vecUdpSocketsMemory boot).fictionet_layer_udpmemoryMemoryInst.AddressListInst addresses a :=
  ⟨⟨_, _, _⟩, rfl, rfl, rfl⟩

theorem udpAddresses_read_borrowed (boot : Bootstrap) (addresses : UdpAddresses) :
    ∃ a, ReadsAs (borrowUdpSocketsMemory boot).fictionet_layer_udpmemoryMemoryInst.AddressListInst addresses a :=
  ⟨⟨_, _, _⟩, rfl, rfl, rfl⟩

/-- `permit_ipv4_bootstrap` on owned memory. -/
theorem bootstrapUdp_owned_permit (boot : Bootstrap) {tcp : sockets.TcpMemory TM TE B G C O}
    {before after : sockets.SocketSet TM Unit TE B G C O _ _ _ _ _} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.udp.BootstrapError}
    (ran : sockets.SocketSet.permit_ipv4_bootstrap tcp (vecUdpSocketsMemory boot) before handle = ok (answer, after)) :
    UdpPermitCall (vecUdpSocketsMemory boot) before handle answer after :=
  socketSet_permit_ipv4_bootstrap_call (vecUdpStorageLaws boot).rows ran

theorem bootstrapUdp_borrowed_permit (boot : Bootstrap) {tcp : sockets.TcpMemory TM TE B G C O}
    {before after : sockets.SocketSet TM Unit TE B G C O _ _ _ _ _} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.udp.BootstrapError}
    (ran : sockets.SocketSet.permit_ipv4_bootstrap tcp (borrowUdpSocketsMemory boot) before handle =
      ok (answer, after)) :
    UdpPermitCall (borrowUdpSocketsMemory boot) before handle answer after :=
  socketSet_permit_ipv4_bootstrap_call (borrowUdpStorageLaws boot).rows ran

/-- `end_ipv4_bootstrap` on owned memory. -/
theorem bootstrapUdp_owned_end (boot : Bootstrap) {tcp : sockets.TcpMemory TM TE B G C O}
    {before after : sockets.SocketSet TM Unit TE B G C O _ _ _ _ _} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.InvalidHandle}
    (ran : sockets.SocketSet.end_ipv4_bootstrap tcp (vecUdpSocketsMemory boot) before handle = ok (answer, after)) :
    UdpEndCall (vecUdpSocketsMemory boot) before handle answer after :=
  socketSet_end_ipv4_bootstrap_call (vecUdpStorageLaws boot).rows (vecUdpEntriesLawful boot) ran

theorem bootstrapUdp_borrowed_end (boot : Bootstrap) {tcp : sockets.TcpMemory TM TE B G C O}
    {before after : sockets.SocketSet TM Unit TE B G C O _ _ _ _ _} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.InvalidHandle}
    (ran : sockets.SocketSet.end_ipv4_bootstrap tcp (borrowUdpSocketsMemory boot) before handle = ok (answer, after)) :
    UdpEndCall (borrowUdpSocketsMemory boot) before handle answer after :=
  socketSet_end_ipv4_bootstrap_call (borrowUdpStorageLaws boot).rows (borrowUdpEntriesLawful boot) ran

end StackGlue.Poll
