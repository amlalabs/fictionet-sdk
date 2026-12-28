import FictionetRouter.Groups.queue_Queue_slot
import FictionetRouter.Groups.queue_Queue_impl_at_hand
import FictionetRouter.Groups.queue_Queue_at_hand_mut
import RouterProofs.Inv.Room

/-! # Effect of `Queue::slot`, `Queue::at_hand`, and `Queue::at_hand_mut`

This is the only file that unfolds `queue.Queue.slot`, `queue.Queue.impl.at_hand`,
and `queue.Queue.at_hand_mut`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Queue

/-- `Queue::slot` reads slot `at_` when `at_` is in bounds. -/
theorem slot_spec {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (q : queue.Queue P) (at_ : Usize)
    (hat : at_.val < (slotsIn q.slots).length) :
    queue.Queue.slot room q at_ = ok ((slotsIn q.slots)[at_.val]) := by
  obtain ⟨s, x, hall, hidx, _, hx⟩ := Room.get_at hRoom q.slots at_ hat
  unfold queue.Queue.slot
  rw [hall, bind_ok, hidx, hx]

/-- `Queue::at_hand` reads the slot at `q.at_hand` when in bounds. -/
theorem at_hand_spec {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (q : queue.Queue P)
    (hat : q.at_hand.val < (slotsIn q.slots).length) :
    queue.Queue.impl.at_hand room q = ok ((slotsIn q.slots)[q.at_hand.val]) := by
  obtain ⟨s, x, hall, hidx, _, hx⟩ := Room.get_at hRoom q.slots q.at_hand hat
  unfold queue.Queue.impl.at_hand
  rw [hall, bind_ok, hidx, hx]

/-- `Queue::at_hand_mut` borrows `q.at_hand` mutably and writes updates back at
`q.at_hand`, leaving every queue cursor unchanged. -/
theorem at_hand_mut_spec {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (q : queue.Queue P)
    (hat : q.at_hand.val < (slotsIn q.slots).length) :
    ∃ back : memory.Slot MTU → queue.Queue P,
      queue.Queue.at_hand_mut room q = ok ((slotsIn q.slots)[q.at_hand.val], back) ∧
      ∀ v : memory.Slot MTU,
        slotsIn (back v).slots = (slotsIn q.slots).set q.at_hand.val v ∧
        (back v).first = q.first ∧ (back v).last = q.last ∧
        (back v).free = q.free ∧ (back v).at_hand = q.at_hand := by
  obtain ⟨s, all_back, x, idx_back, hmut, hidx, _, hx, hwrite⟩ :=
    Room.mut_at hRoom q.slots q.at_hand hat
  refine ⟨fun v => { q with slots := all_back (idx_back v) }, ?_, ?_⟩
  · unfold queue.Queue.at_hand_mut
    simp only [hmut, bind_ok, uncurry_apply_pair, hidx, hx]
  · intro v
    exact ⟨(hwrite v).2.2, rfl, rfl, rfl, rfl⟩

end RouterProofs.Queue
