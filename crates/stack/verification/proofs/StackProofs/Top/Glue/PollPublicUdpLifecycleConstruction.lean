import StackProofs.Top.Glue.PollPublicUdpTableAdd
import StackProofs.Effect.Stack.SocketSetNew
import FictionetStack.Groups.sockets_SocketSet_add_udp

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.StorageSliceVec (UdpMemoryLaws UdpStorageLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- SocketSet's public add is the table's, and changes only the UDP table. -/
theorem socketSet_add_udp_native_exact
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (layer : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (memory : UdpMemoryLaws udp)
    {capacity : Usize} {before after : Sockets} {buffers : sockets.layout.UdpBuffers}
    {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (table : UdpSocketOccupiedTable udp before.udp capacity)
    (run : sockets.SocketSet.add_udp tcp udp before buffers = ok (answer, after)) :
    UdpTableAdd udp before.udp buffers answer after.udp ∧
      (∃ larger, UdpSocketOccupiedTable udp after.udp larger) ∧ after = { before with udp := after.udp } := by
  unfold sockets.SocketSet.add_udp at run
  obtain ⟨⟨_, _⟩, add, rest⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj rest
  obtain ⟨did, reached⟩ := udpSockets_add_exact layer entriesLaw memory table add
  exact ⟨did, reached, rfl⟩

#print axioms socketSet_add_udp_native_exact

end StackGlue.Poll
