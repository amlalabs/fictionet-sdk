import StackProofs.Top.Glue.PollPublicUdpSplitSendCommit
import StackProofs.Top.Glue.PollPublicUdpLifecycleOccupancy
import UdpLayer.Top.SendQueue

/-! # A UDP reservation between `send_room` and `send_written`

`send_room` gives a run of the send queue's octets and the entry keeps where the run
is, how long it is and where the call said the datagram goes. Other
public calls may come before `send_written`. This file says what they may do to the
row (`UdpRowAged`, `UdpTableAged`), when the room still stands (`UdpRoomLive`) and what
the table says once it does not (`UdpRoomOver`).

Whether the datagram may go is judged by `send_written`, at that moment. Nothing here
says that it may. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Layer

variable {UM U P Rows Addr : Type}

/-- `Queue.pop` with the storage of `mem`. -/
abbrev udpTxPop (mem : memory.Memory UM U P Rows Addr) (q : Queue U P) : Result (Queue U P) :=
  Queue.pop mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst q

/-- `Queue.place` with the storage of `mem`. -/
abbrev udpTxPlace (mem : memory.Memory UM U P Rows Addr) (q : Queue U P) (len : Usize) : Result (Option Usize) :=
  Queue.place mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst q len

/-- `after` is `before` with other words in its entries: what an entry says of its source
may differ, its addresses and its run do not. -/
structure UdpTxReread (mem : memory.Memory UM U P Rows Addr) (before after : Queue U P) : Prop where
  queue : after = { before with «meta» := after.meta }
  entries : ∃ old new : Slice Meta, mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref before.meta = ok old ∧
    mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref after.meta = ok new ∧ new.length = old.length ∧
    ∀ (i : Nat) m, old.val[i]? = some m → ∃ entry, new.val[i]? = some { m with entry := entry }

/-- What a send queue may become while no call sends on its socket: its oldest
datagrams leave, one `Queue.pop` each, and source checks are read again. Nothing is
added. -/
inductive UdpTxAged (mem : memory.Memory UM U P Rows Addr) : Queue U P → Queue U P → Prop
  | refl (q : Queue U P) : UdpTxAged mem q q
  | popped {q mid next : Queue U P} (aged : UdpTxAged mem q mid) (ran : udpTxPop mem mid = ok next) :
      UdpTxAged mem q next
  | reread {q mid next : Queue U P} (aged : UdpTxAged mem q mid) (read : UdpTxReread mem mid next) :
      UdpTxAged mem q next

/-- What a row may become while no call sends on its socket, binds it or closes it. Its
checks, its lookup, its deferral, its permission and its receive queue are free. -/
structure UdpRowAged (mem : memory.Memory UM U P Rows Addr) (before after : Socket U P) : Prop where
  port : after.port = before.port
  address : after.address = before.address
  remote : after.remote = before.remote
  tx : UdpTxAged mem before.tx after.tx

/-- What a receive queue may become while no call takes from it: what waits there stays, in its order and with its
octets, and arrivals go behind it. -/
def UdpRxGrown (mem : memory.Memory UM U P Rows Addr) (before after : Queue U P) : Prop :=
  ∀ es met pay, UdpQueue.View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      before es met pay →
    ∃ old more met' pay', UdpQueue.View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst after (old ++ more) met' pay' ∧
      old.map (UdpLayerTop.waitingOf pay'.val) = es.map (UdpLayerTop.waitingOf pay.val)

/-- What a poll or a sync may make of a row: it aged, and its receive queue only grew. -/
structure UdpRowPolled (mem : memory.Memory UM U P Rows Addr) (before after : Socket U P) : Prop
    extends UdpRowAged mem before after where
  rx : UdpRxGrown mem before.rx after.rx

/-- Every row aged with its receive queue grown, there are as many, and none lost its permission. -/
structure UdpRowsAged (mem : memory.Memory UM U P Rows Addr) (before after : Rows) : Prop where
  count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count after =
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.count before
  some_ : ∀ i row, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i = ok (some row) →
    ∃ next, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok (some next) ∧ UdpRowPolled mem row next
  none_ : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i = ok none →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok none
  permit : ∀ i row, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i = ok (some row) →
    row.bootstrap = .Acquiring →
    ∃ next, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok (some next) ∧ next.bootstrap = .Acquiring

/-- The row at `i`, if there is one, has no port and nothing waits to be sent on it, and UDP holds no refusal for it. -/
structure UdpRowIdle (mem : memory.Memory UM U P Rows Addr) (u : fictionet_layer_udp.Udp UM U P Rows Addr) (i : Usize) : Prop where
  read : ∃ held, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok held ∧
    ∀ row ∈ held, row.port = 0#u16 ∧ row.tx.len = 0#usize
  unowed : u.send_error.isSome → u.send_error_at ≠ i

end Layer

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "entriesOf" udp => sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp

/-- What a poll may write in an entry: an ICMP error, where a handle can read it. -/
def UdpEntryAged (before after : sockets.UdpEntry) : Prop :=
  after = before ∨ before.state = .Named ∧ ∃ error, after = { before with error := error }

/-- The table tells the same sizes of its sockets' queues. -/
def UdpSizesKept (before after : UdpSocks) : Prop :=
  after.queue_entries = before.queue_entries ∧ after.queue_bytes = before.queue_bytes

/-- What a poll or a sync may do to the socket table. Every entry keeps its tag, its
generation, its settings and its reservation. -/
structure UdpTableMoved (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks) : Prop where
  set : after.set = before.set
  count : after.count = before.count
  sizes : UdpSizesKept before after
  entries : ∀ old, (entriesOf udp).as_ref before.entries = ok old →
    ∃ new, (entriesOf udp).as_ref after.entries = ok new ∧ new.length = old.length ∧
      ∀ (i : Nat) e, old.val[i]? = some e → ∃ e', new.val[i]? = some e' ∧ UdpEntryAged e e'
  rows : UdpRowsAged (memOf udp) before.udp.rows after.udp.rows

/-- The entry at `i` is the one it was. -/
def UdpEntrySame (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks) (i : Usize) : Prop :=
  ∀ old, (entriesOf udp).as_ref before.entries = ok old →
    ∃ new, (entriesOf udp).as_ref after.entries = ok new ∧ new.val[i.val]? = old.val[i.val]?

/-- What a whole step of a poll does: an idle row stays idle, and nothing is written in its entry. -/
structure UdpTableAged (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks) : Prop
    extends UdpTableMoved udp before after where
  idle : ∀ i, UdpRowIdle (memOf udp) before.udp i →
    UdpRowIdle (memOf udp) after.udp i ∧ UdpEntrySame udp before after i

/-- The room `send_room` gave `handle` still stands: the same room (`pending`) with the
caller's octets (`written`) in it, on a bound row. Since the queue had that place free
(`home`), it has only aged. -/
structure UdpRoomLive (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks)
    (handle : sockets.UdpHandle) (slot : Usize) (row : Socket U P) (pending : sockets.udp.Pending)
    (written : Slice U8) : Prop where
  stands : UdpRoomStands udp table handle slot row pending written
  bound : row.port ≠ 0#u16
  home : ∃ q es met pay,
    UdpQueue.View (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst q es met pay ∧
    udpTxPlace (memOf udp) q pending.len = ok (some pending.place) ∧ UdpTxAged (memOf udp) q row.tx

/-- `handle` has no room: it is refused, or its entry has none. -/
inductive UdpRoomOver (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks)
    (handle : sockets.UdpHandle) : Prop
  | refused (row : sockets.udp.UdpSockets.row_of udp table handle = ok (.Err ()))
  | noRoom {slot : Usize} {entry : sockets.UdpEntry} (selected : UdpSplitEntryAt udp table handle slot entry)
      (none_ : entry.pending.len = core.num.Usize.MAX)

end StackGlue.Poll
