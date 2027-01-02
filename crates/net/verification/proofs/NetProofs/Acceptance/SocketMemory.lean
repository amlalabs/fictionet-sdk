import NetProofs.Lemmas.Calls.Base
import StackProofs.Acceptance.Refused
import StackProofs.Acceptance.TcpTableMemory

/-! # The memory of a socket

A program asks for buffers when it opens a socket (`TcpBuffers`, `UdpBuffers`). Where the network takes memory at an open
(`AT_OPEN`, as on the heap), the socket gets what was asked for. Where it has all its memory from the start, a free socket
has the sizes that `Limits` gave it, and the open takes one that has at least as much: the one with the fewest bytes, then
the one that holds the fewest runs of early TCP data or datagrams, and of several the first in `Limits`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls
open StackAccept (TcpHolds)
open TcpProtoSpec.HostCalls (rowPlaces RowPlaces)

set_option autoImplicit false

namespace NetAccept

abbrev TcpBuffers := sockets.layout.TcpBuffers
abbrev UdpBuffers := sockets.layout.UdpBuffers

variable {p : PublicProfile} (n : NetOf p)

/-- The entries of the two tables. -/
def TcpEntries (entries : Slice sockets.TcpEntry) : Prop :=
  p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref n.sockets.tcp.entries = ok entries
def UdpEntries (entries : Slice sockets.UdpEntry) : Prop :=
  p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref n.sockets.udp.entries = ok entries

/-! ## TCP -/

/-- What memory the row `row` has, with a socket or without. -/
noncomputable def tcpMemoryOf (row : Nat) : RowPlaces :=
  rowPlaces p.tcp.fictionet_layer_tcpmemoryMemoryInst n.sockets.tcp.host.rows row

/-- The socket on `row` has the buffers it was opened with: those asked for, or larger ones where they came with the
network. -/
def TcpHas (row : Nat) (buffers : TcpBuffers) : Prop :=
  (p.tcp.AT_OPEN = ok true → ∃ places, sockets.layout.TcpPlaces.at_open buffers = ok places ∧
    tcpMemoryOf n row = StackEffect.StorageSliceVec.memoryPlaces places) ∧
  TcpHolds buffers (tcpMemoryOf n row)

/-- A socket with `buffers` can have the row: it is free, can be used once more, and has memory enough. Where memory is
taken at an open, a free row has none. -/
def TcpSuits (buffers : TcpBuffers) (row : Nat) : Prop :=
  ∃ entries e, TcpEntries n entries ∧ entries.val[row]? = some e ∧ e.state = .Free ∧ e.generation < core.num.U32.MAX ∧
    (tcpMemoryOf n row).HasMemory ∧ TcpHolds buffers (tcpMemoryOf n row)

/-- So many rows are there for sockets with `buffers`. -/
def TcpRoom (buffers : TcpBuffers) (count : Nat) : Prop :=
  ∃ rows : List Nat, rows.Nodup ∧ rows.length = count ∧ ∀ row ∈ rows, TcpSuits n buffers row

/-- Where the memory is there from the start, the sockets on `rows` have the smallest that were free and large enough:
none that was left has fewer bytes, or as many and holds fewer early runs, or as many of both and an earlier place. -/
def TcpPicked (buffers : TcpBuffers) (rows : List Nat) : Prop :=
  p.tcp.AT_OPEN = ok false → ∀ row ∈ rows, TcpSuits n buffers row ∧ ∀ other, TcpSuits n buffers other → other ∉ rows →
    let bytes (row : Nat) := (tcpMemoryOf n row).receive_bytes.val + (tcpMemoryOf n row).send_bytes.val
    let runs (row : Nat) := (tcpMemoryOf n row).early_runs.val
    bytes row < bytes other ∨ bytes row = bytes other ∧ (runs row < runs other ∨ runs row = runs other ∧ row < other)

/-! ## UDP -/

/-- The row `row` has two queues of the size `sizes`, with a socket or without. -/
def UdpQueues (row : Nat) (sizes : fictionet_layer_udp.memory.QueueSizes) : Prop :=
  ∃ i : Usize, i.val = row ∧ fictionet_layer_udp.Udp.queue_sizes p.udp.fictionet_layer_udpmemoryMemoryInst
    n.sockets.udp.udp i = ok (some sizes)

/-- The socket on `row` has the queues it was opened with, or larger ones where they came with the network. -/
def UdpHas (row : Nat) (buffers : UdpBuffers) : Prop :=
  ∃ sizes, UdpQueues n row sizes ∧ (p.udp.AT_OPEN = ok true → sizes = ⟨buffers.datagrams, buffers.bytes⟩) ∧
    buffers.datagrams ≤ sizes.entries ∧ buffers.bytes ≤ sizes.payload_bytes

/-- A socket with `buffers` can have the row, whose queues have the size `sizes`. The row is free and can be used once more.
Where the network has all its memory from the start, so is that of a closed socket whose last datagram has gone. -/
def UdpSuits (buffers : UdpBuffers) (row : Nat) (sizes : fictionet_layer_udp.memory.QueueSizes) : Prop :=
  ∃ entries e, UdpEntries n entries ∧ entries.val[row]? = some e ∧ e.generation < core.num.U32.MAX ∧
    (e.state = .Free ∨ p.udp.AT_OPEN = ok false ∧ e.state = .Leaving ∧ ∃ (i : Usize) (socket : _), i.val = row ∧
      p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row n.sockets.udp.udp.rows i =
        ok (some socket) ∧ socket.tx.len = 0#usize) ∧
    UdpQueues n row sizes ∧ buffers.datagrams ≤ sizes.entries ∧ buffers.bytes ≤ sizes.payload_bytes

/-- A row is there for a socket with `buffers`. -/
def UdpRoom (buffers : UdpBuffers) : Prop := ∃ row sizes, UdpSuits n buffers row sizes

/-- Where the memory is there from the start, the socket on `row` has the smallest that was free and large enough: by its
bytes, then by its datagrams, then by its place. -/
def UdpPicked (buffers : UdpBuffers) (row : Nat) : Prop :=
  p.udp.AT_OPEN = ok false → ∃ sizes, UdpSuits n buffers row sizes ∧ ∀ other held, UdpSuits n buffers other held →
    other ≠ row → sizes.payload_bytes < held.payload_bytes ∨ sizes.payload_bytes = held.payload_bytes ∧
      (sizes.entries < held.entries ∨ sizes.entries = held.entries ∧ row < other)

end NetAccept
