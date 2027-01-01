import StackProofs.Top.Glue.PollPublicUdpSplitSendBytes
import FictionetStack.Groups.sockets_udp_UdpSendError
import FictionetStack.Groups.sockets_udp_calls_unheld
import StackProofs.Top.Glue.UdpStackHolds
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_send_written
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_send_room
import StackProofs.Top.Glue.UdpEndsNow
import StackProofs.Top.Glue.UdpOptionsFit

/-! # What `UdpSockets.send_room` and `UdpSockets.send_written` each do

The two calls are separate. `send_room` reserves a run of the send queue's octets
and gives it to the caller. Nothing is queued by it. `send_written` queues the
datagram the reservation describes, with the octets that lie in the run then, and
judges it as `send_slice` judges a datagram at that moment. Any other call may come
between them, and the second may never come. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec
open UdpLayerRfc (toAddress)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "entriesOf" udp => sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp

/-- `handle` selects `entry`, on row `slot` of `table`: the row lookup both calls
make, the entry there, and the tag they share. -/
structure UdpSplitEntryAt (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks)
    (handle : sockets.UdpHandle) (slot : Usize) (entry : sockets.UdpEntry) : Prop where
  selected : sockets.udp.UdpSockets.row_of udp table handle = ok (.Ok slot)
  row : slot.val = handle.row.val
  read : ∃ entries, (entriesOf udp).as_ref table.entries = ok entries ∧ entries.val[slot.val]? = some entry
  tag : entry.tag = handle.tag

/-- The entries went from `before` to `after` by one write: place `slot`, which held
`entry`, now holds `next`. -/
def UdpSplitEntryWritten (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UE) (slot : Usize)
    (entry next : sockets.UdpEntry) : Prop :=
  ∃ old new : Slice sockets.UdpEntry, (entriesOf udp).as_ref before = ok old ∧
    (entriesOf udp).as_ref after = ok new ∧ old.val[slot.val]? = some entry ∧
    new.val = old.val.set slot.val next

/-- The rows went from `before` to `after` by one write: row `slot`, which held
`row`, now holds `next`. -/
structure UdpSplitRowWritten (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : Rows) (slot : Usize)
    (row next : Socket U P) : Prop where
  read : (rowsOf udp).row before slot = ok (some row)
  wrote : (rowsOf udp).row after slot = ok (some next)
  count : (rowsOf udp).count after = (rowsOf udp).count before
  other : ∀ j, j ≠ slot → (rowsOf udp).row after j = (rowsOf udp).row before j

/-- Every row reads as it did. -/
structure UdpSplitRowsSame (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : Rows) : Prop where
  count : (rowsOf udp).count after = (rowsOf udp).count before
  rows : ∀ j, (rowsOf udp).row after j = (rowsOf udp).row before j

/-- `Queue.place` on the row's send queue. -/
abbrev udpSplitPlace (udp : sockets.UdpMemory UM UE U P Rows Addr) (row : Socket U P) (len : Usize) :
    Result (Option Usize) :=
  Queue.place (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
    (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
    row.tx len

/-- Why a send queue has no room for `len` octets. -/
abbrev udpNoRoom (udp : sockets.UdpMemory UM UE U P Rows Addr) (tx : Queue U P) (len : Usize) :
    Result sockets.udp.UdpSendError :=
  sockets.udp_calls.no_room (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
    (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
    (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst tx len

theorem udpNoRoom_of_view {udp : sockets.UdpMemory UM UE U P Rows Addr} {tx : Queue U P} {es : List Meta} {met : Slice Meta}
    {octets : Slice U8} (view : UdpQueue.View (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst tx es met octets) (len : Usize) :
    udpNoRoom udp tx len = ok (if octets.len < len then .TooLarge else .WouldBlock) := by
  unfold udpNoRoom sockets.udp_calls.no_room Queue.sizes
  simp only [view.hmeta, view.hpay, Std.bind_ok]
  split <;> rfl

/-- The source and its check that native code finds for a datagram of `len` octets to `to_` from
`row` of `table`, under the sizes of UDP's Length field. A send that names no source has
the one the host chooses now (`UdpSourced`). -/
abbrev udpSplitEnds (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks) {im : _root_.Ip.Calls.IpMemory}
    (st : stackOn! lm im) (row : Socket U P)
    (to_ : sockets.udp.UdpTo) (len : Usize) :
    Result (core.result.Result (addresses.Address × SourceCheck) sockets.udp.UdpSendError) :=
  udpEndsFrom (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
    (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
    (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst st row to_ len udpMost
    (table.udp.source4, table.udp.source6)

/-- The entry with the reservation `pending`. -/
def udpEntryReserved (entry : sockets.UdpEntry) (pending : sockets.udp.Pending) : sockets.UdpEntry :=
  { entry with pending := pending }

/-- What goes back when the loan ends: the octets the caller left in the run, or the
refusal, which gave none. -/
def udpRoomReturned (answer : core.result.Result (Slice U8) sockets.udp.UdpSendError) (written : Slice U8) :
    core.result.Result (Slice U8) sockets.udp.UdpSendError :=
  match answer with
  | .Ok _ => .Ok written
  | .Err e => .Err e

/-- What a refused `send_room` leaves: the entries are the same storage, so an
earlier reservation stands, and every row reads as it did, octets included. -/
structure UdpRoomRefused (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks) : Prop where
  frame : after = { before with udp := { before.udp with rows := after.udp.rows } }
  rows : UdpSplitRowsSame udp before.udp.rows after.udp.rows

/-- How many octets a datagram of `len` octets of data has in the queue, its options with it. -/
abbrev udpWhole (entry : sockets.UdpEntry) (len : Usize) : Usize :=
  core.num.Usize.saturating_add len (UScalar.cast .Usize entry.ip_options.count.len)

/-- Native code refuses a datagram of `len` octets of data to `to_` now: the socket's IP options can't go there, or
`ends_now` refuses it. -/
inductive UdpSendRefused (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks)
    {im : _root_.Ip.Calls.IpMemory} (st : stackOn! lm im) (slot : Usize) (entry : sockets.UdpEntry) (to_ : sockets.udp.UdpTo)
    (len : Usize) : sockets.udp.UdpSendError → Prop
  | options (stay : ¬ UdpOptionsGo entry.ip_options to_.remote.address) : UdpSendRefused udp table st slot entry to_ len .Unaddressable
  | ends {why : sockets.udp.UdpSendError} (go : UdpOptionsGo entry.ip_options to_.remote.address)
      (now : UdpEndsNow udp table st slot entry.df_mode to_ (udpWhole entry len) (.Err why)) :
      UdpSendRefused udp table st slot entry to_ len why

/-- What one `send_room` answered, and the table it left once the caller had put
`written` in the run. A refusal writes nothing of `written`. -/
inductive UdpSendRoomCall (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : UdpSocks)
    {im : _root_.Ip.Calls.IpMemory} (st : stackOn! lm im) (handle : sockets.UdpHandle) (len : Usize) (to_ : sockets.udp.UdpTo) (written : Slice U8) :
    core.result.Result (Slice U8) sockets.udp.UdpSendError → UdpSocks → Prop
  /-- No entry has the handle's tag on the handle's row. -/
  | invalidHandle (refused : sockets.udp.UdpSockets.row_of udp before handle = ok (.Err ())) :
      UdpSendRoomCall udp before st handle len to_ written (.Err .InvalidHandle) before
  /-- Native code refuses the datagram now. -/
  | refused {after : UdpSocks} {slot : Usize} {entry : sockets.UdpEntry} {why : sockets.udp.UdpSendError}
      (selected : UdpSplitEntryAt udp before handle slot entry)
      (now : UdpSendRefused udp before st slot entry to_ len why)
      (kept : UdpRoomRefused udp before after) :
      UdpSendRoomCall udp before st handle len to_ written (.Err why) after
  /-- The send queue has no run for the octets, or no entry, free. -/
  | full {after : UdpSocks} {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P}
      {ends : addresses.Address × SourceCheck} {why : sockets.udp.UdpSendError}
      (selected : UdpSplitEntryAt udp before handle slot entry)
      (read : (rowsOf udp).row before.udp.rows slot = ok (some row))
      (found : udpSendEnds udp before st entry.df_mode row to_ (udpWhole entry len) = ok (.Ok ends))
      (none_ : udpSplitPlace udp row (udpWhole entry len) = ok none) (kept : UdpRoomRefused udp before after)
      (room : udpNoRoom udp row.tx (udpWhole entry len) = ok why) :
      UdpSendRoomCall udp before st handle len to_ written (.Err why) after
  /-- The run at `place` was found. The socket's options are in front, and the caller got the rest, with the octets
  that lay there, and `written` is there now. The entry keeps where the call says the datagram goes, and the run. An
  earlier reservation is replaced. The row's entries, count, tail, lookup and every other field are as they were. -/
  | room {after : UdpSocks} {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P} {tx : Queue U P}
      {loc : addresses.Address} {check : SourceCheck} {place : Usize} {first old unit : Slice U8}
      (selected : UdpSplitEntryAt udp before handle slot entry)
      (found : udpSendEnds udp before st entry.df_mode row to_ (udpWhole entry len) = ok (.Ok (loc, check)))
      (placed : udpSplitPlace udp row (udpWhole entry len) = ok (some place))
      (read : (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref row.tx.payload = ok old)
      (shown : first.val = udpRunAt old.val (place.val + entry.ip_options.count.len.val) len.val ∧ first.length = len.val)
      (octets : unit.val = udpFront entry.ip_options entry.ip_options.count ++ written.val)
      (front : (udpFront entry.ip_options entry.ip_options.count).length = entry.ip_options.count.len.val)
      (filled : UdpRoomFilled (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx tx place unit)
      (rows : UdpSplitRowWritten udp before.udp.rows after.udp.rows slot row { row with tx := tx })
      (entries : UdpSplitEntryWritten udp before.entries after.entries slot entry
        (udpEntryReserved entry ⟨to_, place, udpWhole entry len, entry.ip_options.count⟩))
      (frame : after = { before with udp := { before.udp with rows := after.udp.rows }, entries := after.entries })
      (goes : udpMayGo st row.bootstrap to_.remote.address (loc, check) = ok true)
      (go : UdpOptionsGo entry.ip_options to_.remote.address) :
      UdpSendRoomCall udp before st handle len to_ written (.Ok first) after

/-- The entry `send_written` queues from `row` for the reservation in `entry`, once it
found the source `loc` and the check `check`. The remote and the run are the
reservation's, and so is the count of its options. The source port, the hop limit and the DF mode are the socket's
now. -/
def udpSplitMeta (row : Socket U P) (entry : sockets.UdpEntry) (loc : addresses.Address) (check : SourceCheck) :
    Meta :=
  UdpBuild.queueMeta loc entry.pending.to.remote.address entry.pending.to.remote.port entry.pending.place
    entry.pending.len (.Outbound row.port check 0#u8 entry.hop_limit entry.df_mode entry.pending.options)

/-- What one `send_written` answered, and the table it left. Every call that finds its
socket takes the reservation away, whatever it then answers. -/
inductive UdpSendWrittenCall (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : UdpSocks)
    {im : _root_.Ip.Calls.IpMemory} (st : stackOn! lm im) (handle : sockets.UdpHandle) : core.result.Result Unit sockets.udp.UdpSendError → UdpSocks → Prop
  /-- No entry has the handle's tag on the handle's row. -/
  | invalidHandle (refused : sockets.udp.UdpSockets.row_of udp before handle = ok (.Err ())) :
      UdpSendWrittenCall udp before st handle (.Err .InvalidHandle) before
  /-- The entry has no reservation. -/
  | noRoom {after : UdpSocks} {slot : Usize} {entry : sockets.UdpEntry}
      (selected : UdpSplitEntryAt udp before handle slot entry)
      (none_ : entry.pending.len = core.num.Usize.MAX)
      (entries : UdpSplitEntryWritten udp before.entries after.entries slot entry
        (udpEntryReserved entry sockets.udp.Pending.NONE))
      (frame : after = { before with entries := after.entries }) :
      UdpSendWrittenCall udp before st handle (.Err .InvalidCount) after
  /-- The entry has no row in the layer. -/
  | noRow {after : UdpSocks} {slot : Usize} {entry : sockets.UdpEntry}
      (selected : UdpSplitEntryAt udp before handle slot entry)
      (reserved : entry.pending.len ≠ core.num.Usize.MAX)
      (missing : (rowsOf udp).row before.udp.rows slot = ok none)
      (entries : UdpSplitEntryWritten udp before.entries after.entries slot entry
        (udpEntryReserved entry sockets.udp.Pending.NONE))
      (frame : after = { before with entries := after.entries }) :
      UdpSendWrittenCall udp before st handle (.Err .InvalidHandle) after
  /-- The queue would put a datagram of that length elsewhere now, or has no room for
  it. The reservation is lost and no row changes. -/
  | moved {after : UdpSocks} {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P} {now : Option Usize}
      (selected : UdpSplitEntryAt udp before handle slot entry)
      (reserved : entry.pending.len ≠ core.num.Usize.MAX)
      (read : (rowsOf udp).row before.udp.rows slot = ok (some row))
      (placed : udpSplitPlace udp row entry.pending.len = ok now) (elsewhere : now ≠ some entry.pending.place)
      (rows : UdpSplitRowsSame udp before.udp.rows after.udp.rows)
      (entries : UdpSplitEntryWritten udp before.entries after.entries slot entry
        (udpEntryReserved entry sockets.udp.Pending.NONE))
      (frame : after = { before with udp := { before.udp with rows := after.udp.rows }, entries := after.entries }) :
      UdpSendWrittenCall udp before st handle (.Err .InvalidCount) after
  /-- The place is free, and native code refuses the datagram now, as `send_slice` would:
  the addresses, the ports or the size are refused, or the source may not go.
  The reservation is lost and no row changes. -/
  | refused {after : UdpSocks} {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P}
      {why : sockets.udp.UdpSendError}
      (selected : UdpSplitEntryAt udp before handle slot entry)
      (reserved : entry.pending.len ≠ core.num.Usize.MAX)
      (read : (rowsOf udp).row before.udp.rows slot = ok (some row))
      (placed : udpSplitPlace udp row entry.pending.len = ok (some entry.pending.place))
      (now : UdpEndsNow udp before st slot entry.df_mode entry.pending.to entry.pending.len (.Err why))
      (rows : UdpSplitRowsSame udp before.udp.rows after.udp.rows)
      (entries : UdpSplitEntryWritten udp before.entries after.entries slot entry
        (udpEntryReserved entry sockets.udp.Pending.NONE))
      (frame : after = { before with udp := { before.udp with rows := after.udp.rows }, entries := after.entries }) :
      UdpSendWrittenCall udp before st handle (.Err why) after
  /-- The datagram is queued, last in its row, on the octets that lie in the run, with
  the source and the check native code finds now. No
  datagram's octets change, and neither does any other field of the row: not its lookup. -/
  | queued {after : UdpSocks} {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P} {tx : Queue U P}
      {loc : addresses.Address} {check : SourceCheck}
      (selected : UdpSplitEntryAt udp before handle slot entry)
      (reserved : entry.pending.len ≠ core.num.Usize.MAX)
      (placed : udpSplitPlace udp row entry.pending.len = ok (some entry.pending.place))
      (ran : Queue.reserve (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst row.tx loc entry.pending.to.remote.address
        entry.pending.to.remote.port (.Outbound row.port check 0#u8 entry.hop_limit entry.df_mode entry.pending.options)
        entry.pending.len = ok (some entry.pending.place, tx))
      (appended : UdpQueueAppended (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
          (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx tx
        (udpSplitMeta row entry loc check))
      (rows : UdpSplitRowWritten udp before.udp.rows after.udp.rows slot row { row with tx := tx })
      (entries : UdpSplitEntryWritten udp before.entries after.entries slot entry
        (udpEntryReserved entry sockets.udp.Pending.NONE))
      (frame : after = { before with udp := { before.udp with rows := after.udp.rows }, entries := after.entries })
      (found : udpSendEnds udp before st entry.df_mode row entry.pending.to entry.pending.len =
        ok (.Ok (loc, check)))
      (goes : udpMayGo st row.bootstrap entry.pending.to.remote.address (loc, check) = ok true) :
      UdpSendWrittenCall udp before st handle (.Ok ()) after

end StackGlue.Poll
