import StackProofs.Top.Glue.PollPublicTcpSplitSendRows
import TcpLayer.Top.Calls.RowTakesSend

/-! # A room between `send_room` and `send_written`

`send_room` lends the first run of the free room. Other public calls may come before
`send_written`. This file says when the room is still the one that was lent, with the
caller's octets in it, and what holds once it is not.

The table keeps only the length of the room and a 64-bit poll count. That count comes
round again after 2^64 polls, so the two being equal does not say which room it is.
`TcpRoomStands` is therefore used only along a history that starts at the loan. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Storage
open TcpLayerTopInv (TcpStorageLaws RingWf bufLaw)

set_option autoImplicit false

namespace StackGlue.Poll

/-- What SEND reads of a connection: its buffer, its name, its state and the first
octet not acknowledged; and its two ends. The calls that leave a room alone leave all of it alone, and the
reset the connection owes, but for an active OPEN of another row that is taken (`dialed`):
before its SYN leave the resets between the same two sockets. -/
structure TcpConnSendKept {B G : Type} (before after : conn.Conn B G) (dialed : Bool := false) : Prop where
  buffer : after.send_buffer = before.send_buffer
  generation : after.generation = before.generation
  orphaned : after.orphaned = before.orphaned
  state : after.incarnation.state = before.incarnation.state
  fin : after.incarnation.send.fin = before.incarnation.send.fin
  una : after.incarnation.send.una = before.incarnation.send.una
  ends : after.incarnation.ends = before.incarnation.ends
  reset : dialed = false → after.reset = before.reset

/-- One room given by `send_room`: the handle, the row, the connection, the poll count,
where the run starts in the buffer's storage, and the octets the caller left in it. The
run is `written.length` octets long. -/
structure TcpRoomLoan where
  handle : sockets.TcpHandle
  slot : Usize
  generation : U64
  epoch : U64
  place : Nat
  written : Slice U8

/-- The loan's run in a ring: it starts where the free room starts, lies in the free room
and in the storage in one piece, and holds the caller's octets. -/
structure TcpRoomRun {B : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (law : PoolProofs.Lawful bR bM) (loan : TcpRoomLoan) (r : ring.Ring B) : Prop where
  wf : RingWf law r
  nonempty : 0 < loan.written.length
  place : loan.place = (r.start.val + r.len.val) % (law.view r.storage).length
  whole : loan.written.length = tcpFirstRun law r
  octets : ∀ i, i < loan.written.length → (law.view r.storage).val[loan.place + i]? = loan.written.val[i]?

variable {TM TE B G C O : Type}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- The room `loan` is still given in `table`. -/
structure TcpRoomStands (tcp : sockets.TcpMemory TM TE B G C O)
    (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst) (loan : TcpRoomLoan) (table : TcpSocks) :
    Prop where
  entry : ∃ entry, TcpEntryAt tcp table loan.handle loan.slot entry ∧
    entry.opened = some loan.generation ∧ entry.room.val = loan.written.length ∧ entry.room_epoch = loan.epoch
  epoch : table.epoch = loan.epoch
  touched : table.touched = true
  given : table.room_given = true
  row : ∃ conn, tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
      table.host.rows loan.slot = ok (some conn) ∧ conn.generation = loan.generation ∧ conn.orphaned = false ∧
    TcpTop.TakesSend (bufLaw laws) conn ∧ TcpRoomRun (bufLaw laws) loan conn.send_buffer

/-- What the table says right after a room ended: the handle is refused, or the entry
has no room, or the room it keeps is of the poll count before. -/
inductive TcpRoomOver (tcp : sockets.TcpMemory TM TE B G C O) (loan : TcpRoomLoan) (table : TcpSocks) : Prop
  | refused (row : sockets.tcp.TcpSockets.row_of tcp table loan.handle = ok (.Err ()))
  | noRoom {slot : Usize} {entry : sockets.TcpEntry} (selected : TcpEntryAt tcp table loan.handle slot entry)
      (none : entry.room = 0#usize)
  | pollEnded {slot : Usize} {entry : sockets.TcpEntry} (selected : TcpEntryAt tcp table loan.handle slot entry)
      (kept : entry.room_epoch = loan.epoch) (next : table.epoch = core.num.U64.wrapping_add loan.epoch 1#u64)

end StackGlue.Poll
