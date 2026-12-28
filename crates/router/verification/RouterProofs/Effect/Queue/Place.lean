import FictionetRouter.Groups.queue_Place
import RouterProofs.Effect.Queue.Len

/-! # Effect of `Queue::place`

This is the only file that unfolds `queue.Queue.place`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Queue

/-- `Queue::place` returns `some ⟨before, at⟩` when `at` is in bounds and `none`
otherwise. -/
theorem place_spec {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (q : queue.Queue P) (before at_ : Usize) :
    queue.Queue.place room q before at_ =
      ok (if at_.val < (slotsIn q.slots).length then some ⟨before, at_⟩ else none) := by
  obtain ⟨n, hlen, hn⟩ := len_spec hRoom q
  unfold queue.Queue.place
  rw [hlen, bind_ok]
  by_cases h : at_.val < (slotsIn q.slots).length
  · have hge : ¬ (at_ ≥ n) := by
      show ¬ (n.val ≤ at_.val)
      omega
    simp only [h, hge, ↓reduceIte]
  · have hge : at_ ≥ n := by
      show n.val ≤ at_.val
      omega
    simp only [h, hge, ↓reduceIte]

end RouterProofs.Queue
