import FictionetRouter.Groups.queue_Queue_has_free
import FictionetRouter.Groups.queue_Queue_take_free
import FictionetRouter.Groups.queue_Queue_give_back
import RouterProofs.Effect.Queue.Len

/-! # Effect of `Queue::has_free`, `Queue::take_free`, and `Queue::give_back`

This is the only file that unfolds `queue.Queue.has_free`,
`queue.Queue.take_free`, and `queue.Queue.give_back`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Queue

/-- `Queue::has_free` returns whether `q.free` is in bounds. -/
theorem has_free_spec {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (q : queue.Queue P) :
    queue.Queue.has_free room q = ok (decide (q.free.val < (slotsIn q.slots).length)) := by
  obtain ⟨n, hlen, hn⟩ := len_spec hRoom q
  unfold queue.Queue.has_free
  rw [hlen, bind_ok]
  congr 1
  by_cases h : q.free.val < (slotsIn q.slots).length
  · have hlt : q.free < n := by show q.free.val < n.val; omega
    simp only [h, hlt, decide_true]
  · have hlt : ¬ (q.free < n) := by show ¬ (q.free.val < n.val); omega
    simp only [h, hlt, decide_false]

/-- `Queue::take_free` returns `none` unchanged when no slot is free, or pops
`q.free` and advances `free` to `slots[q.free].next`. -/
theorem take_free_spec {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (q : queue.Queue P) :
    ∃ (out : Option Usize) (q' : queue.Queue P),
      queue.Queue.take_free room q = ok (out, q') ∧
      (q.free.val ≥ (slotsIn q.slots).length → out = none ∧ q' = q) ∧
      (∀ hlt : q.free.val < (slotsIn q.slots).length,
        out = some q.free ∧
        q' = { q with free := ((slotsIn q.slots)[q.free.val]).next }) := by
  obtain ⟨n, hlen, hn⟩ := len_spec hRoom q
  unfold queue.Queue.take_free
  rw [hlen, bind_ok]
  by_cases hlt : q.free.val < (slotsIn q.slots).length
  · have hge : ¬ (q.free ≥ n) := by show ¬ (n.val ≤ q.free.val); omega
    obtain ⟨s, x, hall, hidx, _, hx⟩ := Room.get_at hRoom q.slots q.free hlt
    refine ⟨some q.free, { q with free := x.next }, ?_, ?_, ?_⟩
    · simp only [hge, ↓reduceIte, hall, bind_ok, hidx]
    · intro hcontra; omega
    · intro _; exact ⟨rfl, by rw [hx]⟩
  · have hge : q.free ≥ n := by show n.val ≤ q.free.val; omega
    refine ⟨none, q, ?_, ?_, ?_⟩
    · simp only [hge, ↓reduceIte]
    · intro _; exact ⟨rfl, rfl⟩
    · intro hcontra; exact absurd hcontra hlt

/-- `Queue::give_back` pushes `at_` onto the free list when `at_` is in bounds,
leaving `first`, `last`, and `at_hand` unchanged. -/
theorem give_back_spec {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (q : queue.Queue P) (at_ : Usize)
    (hat : at_.val < (slotsIn q.slots).length) :
    ∃ q' : queue.Queue P,
      queue.Queue.give_back room q at_ = ok q' ∧
      let s := (slotsIn q.slots)[at_.val]
      slotsIn q'.slots = (slotsIn q.slots).set at_.val { s with next := q.free } ∧
      q'.first = q.first ∧ q'.last = q.last ∧ q'.free = at_ ∧ q'.at_hand = q.at_hand := by
  obtain ⟨s, all_back, x, idx_back, hmut, hidx, _, hx, hwrite⟩ :=
    Room.mut_at hRoom q.slots at_ hat
  let v : memory.Slot MTU := { x with next := q.free }
  refine ⟨{ q with slots := all_back (idx_back v), free := at_ }, ?_, ?_⟩
  · unfold queue.Queue.give_back
    simp only [hmut, bind_ok, uncurry_apply_pair, hidx, v]
  · refine ⟨?_, rfl, rfl, rfl, rfl⟩
    simpa only [v, hx] using (hwrite v).2.2

end RouterProofs.Queue
