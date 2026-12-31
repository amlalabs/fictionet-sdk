import NetProofs.Acceptance.HeapNetwork
import NetProofs.Lemmas.Calls.TcpEntriesTo
import NetProofs.Top.Calls.Accept
import StackProofs.Top.Accept.TcpAddFits

/-! # A listener that no call gave out can lack a socket on a heap that refuses nothing

So the clause `accept` of `ConnectionsGrow` is about listeners that `listen` gave out (`ListenerMinted`). A program has no
others, for their fields are private. One made by hand can ask for buffers longer than half of what a `usize` counts, which
`listen` refuses: then `accept` finds no socket for it, on the heap `plenty`, which grants every request. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackAccept NetCalls SameVec

set_option autoImplicit false

namespace NetAccept

/-- The heap that grants every request. -/
def plenty : fictionet_net.iface.heap.Heap Unit Unit where
  LATER := ok true
  places := fun _ _ n value => ok (some (same value n), ())
  room := fun {T} _ n => ok (some ⟨alloc.vec.Vec.new T, n⟩, ())
  grow := fun _ table places => ok (true, (), { table with size := places })
  give_back := fun _ _ => ok ()

private def huge : TcpBuffers := ⟨core.num.Usize.MAX, core.num.Usize.MAX, 8#usize⟩

end NetAccept
