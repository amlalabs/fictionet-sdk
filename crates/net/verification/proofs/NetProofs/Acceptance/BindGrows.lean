import NetProofs.Acceptance.HeapProfile
import NetProofs.Acceptance.OpenCalls

/-! # On a heap, the table of the UDP sockets has no limit

`OpenCallsMeet` lets `bind_udp` answer `Full` when no free row has queues enough. On a heap that is not enough: the table
has to ask for one more, and a socket takes its queues when it opens. So `Full` means there that the heap refused a
request of this very call. Where there is no memory to give later (`LATER`), as in memory of the program's, the network
keeps the rows it was made with, and `Full` means that none of them was free with queues enough.

One limit is left, and it is none of the settings: a handle names its row with a `u32`, and a table has at most as many
rows as a `usize` counts.

The statement does not say how much was asked for: a request that is refused is a reason, however large. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

variable {A G D : Type} {acquire : Bool} {driver : device.Device D} {later : fictionet_net.iface.heap.Heap G A}
  {grows : Grows later}

/-- Why a call that led from `n` to `left` found no place for a socket with `buffers`. -/
structure NoQueuesOnHeap (n left : NetOf (heapOf acquire driver grows)) (buffers : UdpBuffers) : Prop where
  /-- The heap refused it one, or there are as many rows as can be. -/
  gives : later.LATER = ok true → ∀ {refusals : G → Nat}, CountsRefusals later refusals →
    refusals n.sockets.udp.udp.rows.heap < refusals left.sockets.udp.udp.rows.heap ∨
      U32.max < left.sockets.udp.entries.written.len.val ∨ Usize.max ≤ left.sockets.udp.entries.written.len.val
  /-- No memory comes later, and no row. -/
  fixed : later.LATER = ok false →
    ¬ UdpRoom n buffers ∧ left.sockets.udp.entries.written.len = n.sockets.udp.entries.written.len

/-- "`Full` when the allocator refuses", or when no row is free where it is not asked. -/
def BindGrows (calls : OpenCalls) : Prop :=
  ∀ {A G D T : Type} {acquire : Bool} {driver : device.Device D}
    {later : fictionet_net.iface.heap.Heap G A} {grows : Grows later}
    {into : core.convert.Into T LocalEnd} {n left : NetOf (heapOf acquire driver grows)} {at_ : T}
    {buffers : UdpBuffers} {options : UdpOptions}, Reached n →
    MadeByNew options.ip_options →
    calls.bindUdp (heapOf acquire driver grows) into n at_ buffers options = ok (.Err .Full, left) →
      NoQueuesOnHeap n left buffers

/-- A free row has no queues, on a heap with memory to give, at every moment of a program: those of its last socket went
back. -/
def QueuesGoBack : Prop :=
  ∀ {A G D : Type} {acquire : Bool} {driver : device.Device D}
    {later : fictionet_net.iface.heap.Heap G A} {grows : Grows later} {n : NetOf (heapOf acquire driver grows)}
    {row : Nat} {entry : sockets.UdpEntry}, later.LATER = ok true → Reached n →
    n.sockets.udp.entries.written.slice.val[row]? = some entry → entry.state = .Free →
      UdpQueues n row fictionet_layer_udp.memory.QueueSizes.NONE

end NetAccept
