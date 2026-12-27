import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsTable
import StackProofs.Top.Glue.ClockedSockets

/-! # The room frame across the poll clock

Moving the TCP table's clock changes only `tcp.now`, which no field of
`TcpSlotFrame` reads: the entries, the poll count, the marks and the rows stay. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

theorem TcpSlotFrame.clocked {TM UM TE B G C O UE U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} (slot : Usize)
    (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) (now micros : U64) :
    TcpSlotFrame tcp slot ss.tcp (clockedSockets ss now micros).tcp :=
  ⟨⟨TcpEntryRoomKept.of_same rfl, rfl, id, id⟩, (TcpSlotFrame.refl slot ss.tcp).row⟩

#print axioms TcpSlotFrame.clocked

end StackGlue.Poll
