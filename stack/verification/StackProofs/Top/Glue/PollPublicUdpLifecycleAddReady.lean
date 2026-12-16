import StackProofs.Top.Glue.PollPublicUdpLifecycleAddLayerFrame
import StackProofs.Top.Glue.PollEntryLiveSocket

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The actual occupied table gives the scheduler's zero-occupied case and
its physical row count, even when it contains Leaving rows. -/
theorem UdpSocketOccupiedTable.socket_ready
    {ss : Sockets} {capacity : Usize} (table : UdpSocketOccupiedTable udp ss.udp capacity) :
    PrefixUdp.socketReady udp ss :=
  ⟨⟨capacity, table.rowCount⟩, by
    intro n counted zero i sock inside read
    obtain rfl := Library.ok_inj (counted.symm.trans table.rowCount)
    exact table.physically_empty_of_zero_count zero i sock inside read⟩

/-- The actual returned table supplies all
post-allocation scheduler queue facts. -/
theorem socketSet_add_udp_ready
    (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : Sockets} {capacity : Usize} {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (table : UdpSocketOccupiedTable udp before.udp capacity)
    (run : sockets.SocketSet.add_udp tcp udp before = ok (answer, after)) :
    PrefixUdp.socketReady udp after ∧
      UdpAddScan udp capacity before.udp 0#usize answer after.udp ∧
      UdpSocketOccupiedTable udp after.udp capacity ∧
      after.tcp = before.tcp ∧ UdpAddLayerFrame udp before.udp.udp after.udp.udp := by
  obtain ⟨scan, reached, tcpEq, frame⟩ := socketSet_add_udp_layer_frame rows entriesLaw table run
  exact ⟨reached.socket_ready, scan, reached, tcpEq, frame⟩

#print axioms UdpSocketOccupiedTable.socket_ready
#print axioms socketSet_add_udp_ready

end StackGlue.Poll
