import NetProofs.Acceptance.HeapProfile
import NetProofs.Acceptance.OpenCalls

/-! # On a heap, the table of the UDP sockets has no limit

`OpenCallsMeet` lets `bind_udp` answer `Full` when no row is free. On a heap that is not enough: the table has to ask
for one more. So `Full` means there that the heap refused a request of this very call. The text does not say how much
was asked for. That is `NetCalls.heap_more`: the last request that a table is refused is for one place more than it has
values.

Two limits are left, and neither is one of the settings. A handle names its row with a `u32`. And no queue is longer
than half of what a `usize` counts: a network that was made without a UDP socket may have been given such a size. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

/-- "`Full` when the allocator refuses." -/
def BindGrows (calls : OpenCalls) : Prop :=
  ∀ {A G D T : Type} {acquire : Bool} {R MB : Usize} {driver : device.Device D}
    {later : fictionet_net.iface.heap.Heap G A} {grows : Grows later} {refusals : G → Nat}
    {into : core.convert.Into T LocalEnd} {n left : NetOf (heapOf acquire R MB driver grows)} {at_ : T}
    {options : UdpOptions}, CountsRefusals later refusals → Reached n →
    calls.bindUdpWith (heapOf acquire R MB driver grows) into n at_ options = ok (.Err .Full, left) →
      refusals n.sockets.udp.udp.rows.heap < refusals left.sockets.udp.udp.rows.heap ∨
      U32.max ≤ n.sockets.udp.entries.written.len.val ∨
      Usize.max / 2 < n.sockets.udp.queue_entries.val ∨ Usize.max / 2 < n.sockets.udp.queue_bytes.val

end NetAccept
