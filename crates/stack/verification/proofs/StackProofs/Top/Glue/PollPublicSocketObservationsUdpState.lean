import StackProofs.Lemmas.StackStorageSliceVec
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressReadNative
import UdpLayer.Step.Receive
import UdpLayer.Top.OptionsHeld
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_peek
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_peek_options
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_status_at
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_options
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_peek_slice
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_status

/-! # What the public reads of a UDP socket answer: the statement

`options`, `status`, `peek` and `peek_slice` take the socket table by shared
reference. The translated calls return no table, so there is nothing to write
back and the datagram read stays the oldest. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpQueue Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

section
variable (udp : sockets.UdpMemory UM UE U P Rows Addr)

/-- `handle` selects `entry`, on row `slot` of `table`, and `row` is what the UDP
layer holds there now. This is the current table only: it does not say that the
handle selects anything in a later one. -/
structure UdpSocketAt (table : UdpSocks) (handle : sockets.UdpHandle) (slot : Usize)
    (entry : sockets.UdpEntry) (row : Socket U P) : Prop where
  selected : sockets.udp.UdpSockets.row_of udp table handle = ok (.Ok slot)
  place : slot.val = handle.row.val
  entryAt : ∃ entries, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok entries ∧
    entries.val[slot.val]? = some entry
  tag : entry.tag = handle.tag
  rowAt : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
    table.udp.rows slot = ok (some row)

/-- Both queues of each row read back as lists of entries. Each received entry is
a datagram whose IP options fit in it. -/
def UdpQueuesRead (table : UdpSocks) : Prop :=
  ∀ slot row, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
      table.udp.rows slot = ok (some row) →
    (∃ held metas octets, View udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
        udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst row.rx held metas octets ∧
      ∀ m ∈ held, ∃ source sum options, DatagramAt m source sum options) ∧
    ∃ sent metas octets, View udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst row.tx sent metas octets

/-- What `peek` answers. -/
inductive UdpPeekRead (table : UdpSocks) (handle : sockets.UdpHandle) :
    core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError → Prop
  /-- No entry has the handle's tag on the handle's row. -/
  | stale (refused : sockets.udp.UdpSockets.row_of udp table handle = ok (.Err ())) :
      UdpPeekRead table handle (.Err .InvalidHandle)
  /-- The entry is there and the layer has no row for it. -/
  | missing (slot : Usize) (selected : sockets.udp.UdpSockets.row_of udp table handle = ok (.Ok slot))
      (noRow : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
        table.udp.rows slot = ok none) :
      UdpPeekRead table handle (.Err .InvalidHandle)
  /-- No datagram waits. -/
  | empty (slot : Usize) (entry : sockets.UdpEntry) (row : Socket U P)
      (at_ : UdpSocketAt udp table handle slot entry row) (nothing : row.rx.len = 0#usize) :
      UdpPeekRead table handle (.Err .WouldBlock)
  /-- `m` is the oldest of the datagrams held. `data` is its one run of the row's
  receive storage, after its IP options, and may be empty. The peer is the one
  stored with it. -/
  | datagram (slot : Usize) (entry : sockets.UdpEntry) (row : Socket U P) (m : Meta) (rest : List Meta)
      (metas : Slice Meta) (octets data : Slice U8)
      (at_ : UdpSocketAt udp table handle slot entry row)
      (held : View udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
        udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst row.rx (m :: rest) metas octets)
      (kind : ∃ source sum options, DatagramAt m source sum options)
      (value : data.val = (octetsOf octets.val m).drop (optionsOf m).val)
      (length : data.length + (optionsOf m).val = m.len.val) :
      UdpPeekRead table handle (.Ok (data, ⟨⟨m.remote, m.port⟩, some m.local⟩))

/-- What `peek_options` answers. -/
inductive UdpPeekOptionsRead (table : UdpSocks) (handle : sockets.UdpHandle) :
    core.result.Result (Slice U8) sockets.udp.UdpRecvError → Prop
  /-- `peek` is refused, with the same error. -/
  | refused (why : sockets.udp.UdpRecvError) (peek : UdpPeekRead udp table handle (.Err why)) :
      UdpPeekOptionsRead table handle (.Err why)
  /-- `m` is the oldest of the datagrams held. `options` are the IPv4 options stored with it. -/
  | datagram (slot : Usize) (row : Socket U P) (back : Option (Socket U P) → Rows) (m : Meta) (rest : List Meta)
      (metas : Slice Meta) (octets options : Slice U8)
      (found : UdpHeadFound udp table handle slot row back m rest metas octets)
      (value : options.val = match m.remote with
        | .V4 _ => UdpLayerTop.optionsHeld octets.val m
        | .V6 _ => []) :
      UdpPeekOptionsRead table handle (.Ok options)

/-- What `peek_slice` answers, and the caller's buffer after it. -/
inductive UdpPeekSliceRead (table : UdpSocks) (handle : sockets.UdpHandle) (out : Slice U8) :
    core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError → Slice U8 → Prop
  /-- `peek` is refused. The buffer is as it was. -/
  | refused (why : sockets.udp.UdpRecvError) (peek : UdpPeekRead udp table handle (.Err why)) :
      UdpPeekSliceRead table handle out (.Err why) out
  /-- The datagram is longer than the buffer, which is as it was. -/
  | tooShort (data : Slice U8) (peer : sockets.udp.UdpTo) (peek : UdpPeekRead udp table handle (.Ok (data, peer)))
      (short : out.length < data.length) :
      UdpPeekSliceRead table handle out (.Err .Truncated) out
  /-- The datagram lies at the front of the buffer. The octets after it are as they were. -/
  | copied (data : Slice U8) (peer : sockets.udp.UdpTo) (count : Usize) (written : Slice U8)
      (peek : UdpPeekRead udp table handle (.Ok (data, peer))) (fits : data.length ≤ out.length)
      (counted : count.val = data.length) (bytes : written.val = data.val ++ out.val.drop data.length) :
      UdpPeekSliceRead table handle out (.Ok (count, peer)) written

/-- What `options` answers. -/
inductive UdpOptionsObserved (table : UdpSocks) (handle : sockets.UdpHandle) :
    core.result.Result sockets.udp.UdpOptions sockets.InvalidHandle → Prop
  | stale (refused : sockets.udp.UdpSockets.row_of udp table handle = ok (.Err ())) :
      UdpOptionsObserved table handle (.Err ())
  /-- The settings are the entry's. The layer's row is not read. -/
  | settings (slot : Usize) (entries : Slice sockets.UdpEntry) (entry : sockets.UdpEntry)
      (selected : sockets.udp.UdpSockets.row_of udp table handle = ok (.Ok slot))
      (read : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok entries)
      (entryAt : entries.val[slot.val]? = some entry) (tag : entry.tag = handle.tag) :
      UdpOptionsObserved table handle (.Ok ⟨entry.hop_limit, entry.df_mode, entry.ip_options⟩)

/-- What `status` answers. -/
inductive UdpStatusObserved (table : UdpSocks) (handle : sockets.UdpHandle) :
    core.result.Result sockets.udp.UdpStatus sockets.InvalidHandle → Prop
  | stale (refused : sockets.udp.UdpSockets.row_of udp table handle = ok (.Err ())) :
      UdpStatusObserved table handle (.Err ())
  /-- The entry is there and the layer has no row for it: an answer, not an error. -/
  | missing (slot : Usize) (selected : sockets.udp.UdpSockets.row_of udp table handle = ok (.Ok slot))
      (noRow : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
        table.udp.rows slot = ok none) :
      UdpStatusObserved table handle (.Ok
        { endpoint := ⟨none, 0#u16⟩, is_open := false, can_send := false, can_recv := false
          packet_recv_capacity := 0#usize, packet_send_capacity := 0#usize
          payload_recv_capacity := 0#usize, payload_send_capacity := 0#usize
          send_queue := 0#usize, recv_queue := 0#usize })
  /-- The capacities are the lengths of the row's own queues. `sendQueue` and `recvQueue` count the stored octets of every queued entry. A
  received entry's IP options are counted, though `peek` does not give them. -/
  | socket (slot : Usize) (entry : sockets.UdpEntry) (row : Socket U P) (held sent : List Meta)
      (heldMetas sentMetas : Slice Meta) (heldOctets sentOctets : Slice U8) (sendQueue recvQueue : Usize)
      (at_ : UdpSocketAt udp table handle slot entry row)
      (rx : View udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
        udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst row.rx held heldMetas heldOctets)
      (tx : View udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
        udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst row.tx sent sentMetas sentOctets)
      (recvCount : recvQueue.val = (held.map (·.len.val)).sum)
      (sendCount : sendQueue.val = (sent.map (·.len.val)).sum) :
      UdpStatusObserved table handle (.Ok
        { endpoint := ⟨row.address, row.port⟩, is_open := row.port != 0#u16
          can_send := row.tx.len < Slice.len sentMetas, can_recv := row.rx.len > 0#usize
          packet_recv_capacity := Slice.len heldMetas, packet_send_capacity := Slice.len sentMetas
          payload_recv_capacity := Slice.len heldOctets, payload_send_capacity := Slice.len sentOctets
          send_queue := sendQueue, recv_queue := recvQueue })

end

end StackGlue.Poll
