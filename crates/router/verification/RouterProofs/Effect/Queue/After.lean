import FictionetRouter.Groups.queue_Queue_after
import RouterProofs.Effect.Queue.Place

/-! # Effect of `Queue::after`

This is the only file that unfolds `queue.Queue.after`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Queue

/-- `Queue::after` reads `slots[place.at].next` and returns the next place when
it is in bounds, or `none`. -/
theorem after_spec {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (q : queue.Queue P) (place : queue.Place)
    (hat : place.at.val < (slotsIn q.slots).length) :
    queue.Queue.after room q place =
      ok (let nxt := ((slotsIn q.slots)[place.at.val]).next
          if nxt.val < (slotsIn q.slots).length then some ⟨place.at, nxt⟩ else none) := by
  obtain ⟨s, slot, hall, hidx, _, hslot⟩ := Room.get_at hRoom q.slots place.at hat
  unfold queue.Queue.after
  rw [hall, bind_ok, hidx, bind_ok, hslot]
  exact place_spec hRoom q place.at ((slotsIn q.slots)[place.at.val]).next

end RouterProofs.Queue
