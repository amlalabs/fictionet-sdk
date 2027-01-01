import NetProofs.Acceptance.HeapProfile
import NetProofs.Acceptance.OpenCalls

/-! # On a heap, the table of the TCP sockets has no limit

`OpenCallsMeet` lets `listen` and `connect` answer `Full` when too few free rows have memory enough. On a heap with memory
to give (`LATER`), a free row never has any (`MemoryGoesBack`), and a socket takes its own when it opens. So `Full` means
there that the heap refused a request of this very call, for the table or for the buffers. Where there is none to give, as
in memory of the program's, the network keeps the rows it was made with, and `Full` means that too few of them were free
with memory enough.

Two limits are left, and neither is one of the settings. A handle names its row with a `u32`, and a table has at most as many
rows as a `usize` counts. And TCP gives out 2^64 - 1 names for connections, which only `listen` answers with `Full`.

`Limits` says how many sockets a network starts with. When a socket was given up and its connection is over, its memory
is the heap's again.

The statement does not say how much was asked for: a request that is refused is a reason, however large.

`accept` has no such answer, and no connection is lost for want of memory: it hands the connection over. The listener then
has a place less for a client that waits, until a later `accept` finds memory for it, and it has none less for any other
reason than those of `listen`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls
open TcpProtoSpec.HostCalls (rowPlaces)

set_option autoImplicit false

namespace NetAccept

variable {A G D : Type} {acquire : Bool} {driver : device.Device D} {later : fictionet_net.iface.heap.Heap G A}
  {grows : Grows later}

/-- Why a call that led from `n` to `left` found no place for a socket. `room` says that rows enough were free with memory
enough. -/
structure NoPlaceOnHeap (n left : NetOf (heapOf acquire driver grows)) (room : Prop) : Prop where
  /-- The heap refused it one, or there are as many rows as can be. -/
  gives : later.LATER = ok true → ∀ {refusals : G → Nat}, CountsRefusals later refusals →
    refusals n.sockets.tcp.host.rows.heap < refusals left.sockets.tcp.host.rows.heap ∨
      U32.max < left.sockets.tcp.entries.written.len.val ∨ Usize.max ≤ left.sockets.tcp.entries.written.len.val
  /-- No memory comes later, and no row. -/
  fixed : later.LATER = ok false → ¬ room ∧ left.sockets.tcp.entries.written.len = n.sockets.tcp.entries.written.len

/-- "`Full` when the allocator refuses", or when no row is free where it is not asked. -/
structure ConnectionsGrow (calls : OpenCalls) : Prop where
  listen : ∀ {A G D T : Type} {acquire : Bool} {driver : device.Device D}
    {later : fictionet_net.iface.heap.Heap G A} {grows : Grows later}
    {into : core.convert.Into T ListenEnd} {n left : NetOf (heapOf acquire driver grows)} {at_ : T} {backlog : Usize}
    {buffers : TcpBuffers} {options : TcpOptions}, Reached n →
    calls.listen (heapOf acquire driver grows) into n at_ backlog buffers options = ok (.Err .Full, left) →
      NoPlaceOnHeap n left (TcpRoom n buffers backlog.val) ∨ NoNames left
  connect : ∀ {A G D T S : Type} {acquire : Bool} {driver : device.Device D}
    {later : fictionet_net.iface.heap.Heap G A} {grows : Grows later}
    {toRemote : core.convert.Into T RemoteEnd} {toLocal : core.convert.Into S LocalEnd}
    {n left : NetOf (heapOf acquire driver grows)} {to_ : T} {from_ : S} {buffers : TcpBuffers} {options : TcpOptions},
    Reached n →
    calls.connect (heapOf acquire driver grows) toRemote toLocal n to_ from_ buffers options = ok (.Err .Full, left) →
      NoPlaceOnHeap n left (TcpRoom n buffers 1)
  /-- An `accept` that answers leaves the listener as many sockets as its backlog, but for want of one. -/
  accept : ∀ {A G D : Type} {acquire : Bool} {driver : device.Device D}
    {later : fictionet_net.iface.heap.Heap G A} {grows : Grows later}
    {n left : NetOf (heapOf acquire driver grows)} {listener kept : TcpListener} {answer : Option TcpStream},
    Reached n → ListenerMinted listener.listening →
    calls.accept (heapOf acquire driver grows) n listener = ok (.Ok answer, left, kept) →
      kept.listening.held.val < listener.listening.backlog.val →
        NoPlaceOnHeap n left (TcpRoom left listener.listening.buffers 1) ∨ NoNames left

/-- A free row has no memory, on a heap with memory to give, at every moment of a program: its last connection's went
back. -/
def MemoryGoesBack : Prop :=
  ∀ {A G D : Type} {acquire : Bool} {driver : device.Device D}
    {later : fictionet_net.iface.heap.Heap G A} {grows : Grows later} {n : NetOf (heapOf acquire driver grows)}
    {row : Nat} {entry : sockets.TcpEntry}, later.LATER = ok true → Reached n →
    n.sockets.tcp.entries.written.slice.val[row]? = some entry → entry.state = .Free →
      ¬ (rowPlaces (ownedTcp later).fictionet_layer_tcpmemoryMemoryInst n.sockets.tcp.host.rows row).HasMemory

/-- Nor has a connection in TIME-WAIT that the program closed, at every moment of a program: it waits four minutes, and
needs no memory for it. -/
def WaitingHasNoMemory : Prop :=
  ∀ {A G D : Type} {acquire : Bool} {driver : device.Device D}
    {later : fictionet_net.iface.heap.Heap G A} {grows : Grows later} {n : NetOf (heapOf acquire driver grows)}
    {row : Usize} {entry : sockets.TcpEntry}, later.LATER = ok true → Reached n →
    n.sockets.tcp.entries.written.slice.val[row.val]? = some entry → entry.state = .Leaving →
    fictionet_layer_tcp.stream.Tcp.row_state (ownedTcp later).fictionet_layer_tcpmemoryMemoryInst n.sockets.tcp.host row =
      ok (some .TimeWait) →
      ¬ (rowPlaces (ownedTcp later).fictionet_layer_tcpmemoryMemoryInst n.sockets.tcp.host.rows row.val).HasMemory

end NetAccept
