import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpReportReadsState
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_send_room
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_send_written

/-! # What `TcpSockets.send_room` and `TcpSockets.send_written` each do

The two calls are separate. `send_room` lends the first run of the free room of a
connection's send buffer. What the caller leaves there goes back when the loan
ends, and is not sent. `send_written` then says how many of the octets there are
to be sent. Any other call may come between them, and the second may never come. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section TcpSplitSend

variable {TM TE B G C O : Type}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- `entry`, on row `slot` of `table`, names the live connection `connection`: the
lookup both calls make. -/
structure TcpSendNamed (tcp : sockets.TcpMemory TM TE B G C O) (table : TcpSocks)
    (slot : Usize) (entry : sockets.TcpEntry) (connection : fictionet_interface_streams.tcp.TcpName) : Prop where
  ran : sockets.tcp_calls.TcpSockets.send_name tcp table slot = ok (.Ok connection)
  row : connection.row = slot
  opened : entry.opened = some connection.generation

/-- The entry after `send_room` lent `length` octets at the poll count `epoch`. -/
def tcpEntryRoom (entry : sockets.TcpEntry) (length : Usize) (epoch : U64) : sockets.TcpEntry :=
  { entry with room := length, room_epoch := epoch }

/-- What goes back when the loan ends: the octets the caller left in the room, or
the refusal, which lent nothing. -/
def tcpRoomReturned (answer : core.result.Result (Slice U8) sockets.tcp.SendError) (written : Slice U8) :
    core.result.Result (Slice U8) sockets.tcp.SendError :=
  match answer with
  | .Ok _ => .Ok written
  | .Err e => .Err e

/-- What one `send_room` answered, and the table it left once the caller had put
`written` in the room. A refusal writes nothing of `written` and changes no entry,
so the room of an earlier call stands. -/
inductive TcpSendRoomCall (tcp : sockets.TcpMemory TM TE B G C O) (before : TcpSocks)
    (handle : sockets.TcpHandle) (written : Slice U8) :
    core.result.Result (Slice U8) sockets.tcp.SendError → TcpSocks → Prop
  /-- No entry has the handle's tag on the handle's row. -/
  | invalidHandle (refused : sockets.tcp.TcpSockets.row_of tcp before handle = ok (.Err ())) :
      TcpSendRoomCall tcp before handle written (.Err .InvalidHandle) before
  /-- The entry names no live connection. -/
  | noConnection {slot : Usize} {entry : sockets.TcpEntry}
      (selected : TcpEntryAt tcp before handle slot entry)
      (unnamed : sockets.tcp_calls.TcpSockets.send_name tcp before slot = ok (.Err .InvalidState)) :
      TcpSendRoomCall tcp before handle written (.Err .InvalidState) before
  /-- The connection takes no data in its state. -/
  | notSending {slot : Usize} {entry : sockets.TcpEntry} {connection : fictionet_interface_streams.tcp.TcpName}
      (selected : TcpEntryAt tcp before handle slot entry) (named : TcpSendNamed tcp before slot entry connection)
      (state : fictionet_layer_tcp.stream.Tcp.row_takes_send tcp.fictionet_layer_tcpmemoryMemoryInst
        before.host slot = ok false) :
      TcpSendRoomCall tcp before handle written (.Err .InvalidState) before
  /-- The send buffer is full. -/
  | full {slot : Usize} {entry : sockets.TcpEntry} {connection : fictionet_interface_streams.tcp.TcpName}
      {room : Option (Slice U8 × Slice U8)}
      {back : Option (Slice U8 × Slice U8) → fictionet_layer_tcp.Tcp TM B G C O}
      (selected : TcpEntryAt tcp before handle slot entry) (named : TcpSendNamed tcp before slot entry connection)
      (state : fictionet_layer_tcp.stream.Tcp.row_takes_send tcp.fictionet_layer_tcpmemoryMemoryInst
        before.host slot = ok true)
      (lent : fictionet_layer_tcp.stream.Tcp.send_room tcp.fictionet_layer_tcpmemoryMemoryInst
        before.host connection = ok (room, back))
      (empty : ∀ first second, room = some (first, second) → first.length = 0) :
      TcpSendRoomCall tcp before handle written (.Err .WouldBlock) { before with host := back room }
  /-- `first` was lent, and `written` is there now. The second run goes back as it
  was. The entry keeps the length and the poll count, and the marks `touched` and
  `room_given` are set. -/
  | room {after : TcpSocks} {slot : Usize} {entry : sockets.TcpEntry}
      {connection : fictionet_interface_streams.tcp.TcpName} {first second : Slice U8}
      {back : Option (Slice U8 × Slice U8) → fictionet_layer_tcp.Tcp TM B G C O}
      (selected : TcpEntryAt tcp before handle slot entry) (named : TcpSendNamed tcp before slot entry connection)
      (state : fictionet_layer_tcp.stream.Tcp.row_takes_send tcp.fictionet_layer_tcpmemoryMemoryInst
        before.host slot = ok true)
      (lent : fictionet_layer_tcp.stream.Tcp.send_room tcp.fictionet_layer_tcpmemoryMemoryInst
        before.host connection = ok (some (first, second), back))
      (nonempty : 0 < first.length)
      (left : after = { before with host := back (some (written, second)), entries := after.entries,
                                    touched := true, room_given := true })
      (kept : TcpEntryWritten tcp before { before with entries := after.entries } slot entry
        (tcpEntryRoom entry (Slice.len first) before.epoch)) :
      TcpSendRoomCall tcp before handle written (.Ok first) after

/-- The wrapper's answer to the layer's. -/
def tcpWrittenAnswer : fictionet_interface_streams.tcp.TcpHostAnswer →
    core.result.Result Unit sockets.tcp.SendError
  | .Taken => .Ok ()
  | _ => .Err .InvalidState

/-- What one `send_written` answered, and the table it left. Every call that finds
its socket gives up the socket's room first, whatever it then answers. -/
inductive TcpSendWrittenCall (tcp : sockets.TcpMemory TM TE B G C O) (before : TcpSocks)
    (handle : sockets.TcpHandle) (count : Usize) :
    core.result.Result Unit sockets.tcp.SendError → TcpSocks → Prop
  /-- No entry has the handle's tag on the handle's row. -/
  | invalidHandle (refused : sockets.tcp.TcpSockets.row_of tcp before handle = ok (.Err ())) :
      TcpSendWrittenCall tcp before handle count (.Err .InvalidHandle) before
  /-- Zero gives the room up. Neither the room nor the connection is checked. -/
  | zero {after : TcpSocks} {slot : Usize} {entry : sockets.TcpEntry}
      (selected : TcpEntryAt tcp before handle slot entry) (none : count = 0#usize)
      (cleared : TcpEntryWritten tcp before after slot entry { entry with room := 0#usize }) :
      TcpSendWrittenCall tcp before handle count (.Ok ()) after
  /-- The room is of another poll count, or is shorter than `count`. -/
  | invalidCount {after : TcpSocks} {slot : Usize} {entry : sockets.TcpEntry}
      (selected : TcpEntryAt tcp before handle slot entry) (positive : count ≠ 0#usize)
      (past : entry.room_epoch ≠ before.epoch ∨ entry.room.val < count.val)
      (cleared : TcpEntryWritten tcp before after slot entry { entry with room := 0#usize }) :
      TcpSendWrittenCall tcp before handle count (.Err .InvalidCount) after
  /-- The entry names no live connection now. The layer is not called. -/
  | noConnection {after : TcpSocks} {slot : Usize} {entry : sockets.TcpEntry}
      (selected : TcpEntryAt tcp before handle slot entry) (positive : count ≠ 0#usize)
      (current : entry.room_epoch = before.epoch) (fits : count.val ≤ entry.room.val)
      (unnamed : sockets.tcp_calls.TcpSockets.send_name tcp before slot = ok (.Err .InvalidState))
      (cleared : TcpEntryWritten tcp before after slot entry { entry with room := 0#usize }) :
      TcpSendWrittenCall tcp before handle count (.Err .InvalidState) after
  /-- The layer was called on the host as it stood, and answered `said`. The marks
  of an input are set whatever it answered. -/
  | called {after : TcpSocks} {slot : Usize} {entry : sockets.TcpEntry}
      {connection : fictionet_interface_streams.tcp.TcpName}
      {said : fictionet_interface_streams.tcp.TcpHostAnswer}
      (selected : TcpEntryAt tcp before handle slot entry) (positive : count ≠ 0#usize)
      (current : entry.room_epoch = before.epoch) (fits : count.val ≤ entry.room.val)
      (named : TcpSendNamed tcp before slot entry connection)
      (ran : fictionet_layer_tcp.Tcp.host_call tcp.fictionet_layer_tcpmemoryMemoryInst before.host before.now
        (.SendWritten connection count false) = ok (said, after.host))
      (left : after = { before with host := after.host, entries := after.entries,
                                    due_at := 0#u64, input := true, touched := true })
      (cleared : TcpEntryWritten tcp before { before with entries := after.entries } slot entry
        { entry with room := 0#usize }) :
      TcpSendWrittenCall tcp before handle count (tcpWrittenAnswer said) after

end TcpSplitSend

section PublicState

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- One public `send_room` or one public `send_written`, with its arguments, its
answer and the native call that gave it. `room` is the call and the loan: the table
is the caller's again once `written`, of the length lent, lies in the room. -/
inductive NativeTcpSplitSend (tcp : sockets.TcpMemory TM TE B G C O) (before after : State) : Type where
  | room (handle : sockets.TcpHandle) (answer : core.result.Result (Slice U8) sockets.tcp.SendError)
      (back : core.result.Result (Slice U8) sockets.tcp.SendError → TcpSocks) (written : Slice U8)
      (ran : sockets.tcp_data.TcpSockets.send_room tcp before.sockets.tcp handle = ok (answer, back))
      (length : ∀ first, answer = .Ok first → written.length = first.length)
      (returned : after.sockets.tcp = back (tcpRoomReturned answer written))
      (rest : after = { before with sockets := { before.sockets with tcp := after.sockets.tcp } }) :
      NativeTcpSplitSend tcp before after
  | written (handle : sockets.TcpHandle) (count : Usize) (answer : core.result.Result Unit sockets.tcp.SendError)
      (ran : sockets.tcp_data.TcpSockets.send_written tcp before.sockets.tcp handle count =
        ok (answer, after.sockets.tcp))
      (rest : after = { before with sockets := { before.sockets with tcp := after.sockets.tcp } }) :
      NativeTcpSplitSend tcp before after

/-- What the call did to the table. -/
def NativeTcpSplitSend.Observation {tcp : sockets.TcpMemory TM TE B G C O} {before after : State}
    (call : NativeTcpSplitSend tcp before after) : Prop :=
  match call with
  | .room handle answer _ octets _ _ _ _ =>
    TcpSendRoomCall tcp before.sockets.tcp handle octets answer after.sockets.tcp
  | .written handle count answer _ _ =>
    TcpSendWrittenCall tcp before.sockets.tcp handle count answer after.sockets.tcp

/-- What either call keeps, whatever it answers. The interface holds the clock, Link
with ARP, and IP with its routes. -/
structure TcpSplitSendKeeps (tcp : sockets.TcpMemory TM TE B G C O) (before after : State) : Prop where
  state : after = { before with sockets := { before.sockets with tcp := after.sockets.tcp } }
  ifaceState : after.ifaceState = before.ifaceState
  dev : after.dev = before.dev
  udp : after.sockets.udp = before.sockets.udp
  set : after.sockets.tcp.set = before.sockets.tcp.set
  count : after.sockets.tcp.count = before.sockets.tcp.count
  now : after.sockets.tcp.now = before.sockets.tcp.now
  epoch : after.sockets.tcp.epoch = before.sockets.tcp.epoch
  called : after.sockets.tcp.called = before.sockets.tcp.called
  reported : after.sockets.tcp.reported = before.sockets.tcp.reported
  pending : after.sockets.tcp.pending = before.sockets.tcp.pending
  handles : ∀ handle, sockets.tcp.TcpSockets.row_of tcp after.sockets.tcp handle =
    sockets.tcp.TcpSockets.row_of tcp before.sockets.tcp handle
  entries : TcpEntriesMetaEq tcp before.sockets.tcp after.sockets.tcp

end PublicState

end StackGlue.Poll
