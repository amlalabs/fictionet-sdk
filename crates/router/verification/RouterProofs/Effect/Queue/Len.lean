import FictionetRouter.Groups.queue_Queue_len
import RouterProofs.Inv.Room

/-! # Effect of `Queue::len`

This is the only file that unfolds `queue.Queue.len`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Queue

/-- `Queue::len` always returns the slot count. -/
theorem len_spec {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (q : queue.Queue P) :
    ∃ n : Usize, queue.Queue.len room q = ok n ∧ n.val = (slotsIn q.slots).length := by
  obtain ⟨s, hall, _, _, hlenVal⟩ := Room.all_spec hRoom q.slots
  refine ⟨Slice.len s, ?_, hlenVal⟩
  unfold queue.Queue.len
  rw [hall, bind_ok]

end RouterProofs.Queue
