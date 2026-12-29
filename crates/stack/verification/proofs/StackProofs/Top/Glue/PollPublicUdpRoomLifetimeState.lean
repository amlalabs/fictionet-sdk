import StackProofs.Top.Glue.PollPublicUdpSplitSendCommit
import StackProofs.Top.Glue.PollPublicUdpLifecycleOccupancy
import UdpLayer.Top.RowsAged
import UdpLayer.Top.SendQueue

/-! # A UDP reservation between `send_room` and `send_written`

`send_room` gives a run of the send queue's octets and the entry keeps where the run
is, how long it is and where the call said the datagram goes. Other
public calls may come before `send_written`. This file says what they may do to the
table (`UdpTableAged`; for its rows, UDP's `UdpRowsAged`), when the room still stands (`UdpRoomLive`) and what
the table says once it does not (`UdpRoomOver`).

Whether the datagram may go is judged by `send_written`, at that moment. Nothing here
says that it may. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

section Layer

variable {UM U P Rows Addr : Type}

/-- `Queue.place` with the storage of `mem`. -/
abbrev udpTxPlace (mem : memory.Memory UM U P Rows Addr) (q : Queue U P) (len : Usize) : Result (Option Usize) :=
  Queue.place mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst q len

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

theorem UdpSizesKept.queues {before after : UdpSocks} (kept : UdpSizesKept before after) {cap : Nat}
    (queues : before.queue_entries.val ≠ 0 ∧ cap ≤ before.queue_bytes.val) :
    after.queue_entries.val ≠ 0 ∧ cap ≤ after.queue_bytes.val := by
  rwa [kept.1, kept.2]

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
caller's octets (`written`) in it, on a bound row, and no queued datagram holds any of its octets (`home`). -/
structure UdpRoomLive (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks)
    (handle : sockets.UdpHandle) (slot : Usize) (row : Socket U P) (pending : sockets.udp.Pending)
    (written : Slice U8) : Prop where
  stands : UdpRoomStands udp table handle slot row pending written
  bound : row.port ≠ 0#u16
  home : RoomFree (memOf udp) row.tx pending.place pending.len

/-- `handle` has no room: it is refused, or its entry has none. -/
inductive UdpRoomOver (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks)
    (handle : sockets.UdpHandle) : Prop
  | refused (row : sockets.udp.UdpSockets.row_of udp table handle = ok (.Err ()))
  | noRoom {slot : Usize} {entry : sockets.UdpEntry} (selected : UdpSplitEntryAt udp table handle slot entry)
      (none_ : entry.pending.len = core.num.Usize.MAX)

end StackGlue.Poll
