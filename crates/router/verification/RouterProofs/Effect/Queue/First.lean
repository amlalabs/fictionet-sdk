import FictionetRouter.Groups.queue_END
import RouterProofs.Effect.Queue.Place

/-! # Effect of `Queue::first`

This is the only file that unfolds `queue.Queue.impl.first`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Queue

/-- `Queue::first` returns the head place when `q.first` is in bounds, or `none`. -/
theorem first_spec {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (q : queue.Queue P) :
    queue.Queue.impl.first room q =
      ok (if q.first.val < (slotsIn q.slots).length then some ⟨queue.END, q.first⟩ else none) := by
  unfold queue.Queue.impl.first
  exact place_spec hRoom q queue.END q.first

end RouterProofs.Queue
