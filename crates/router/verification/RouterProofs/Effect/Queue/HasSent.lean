import FictionetRouter.Groups.queue_Queue_has_sent
import FictionetRouter.Groups.queue_Queue_is_asked
import RouterProofs.Inv.Room

/-! # Effect of `Queue::has_sent` and `Queue::is_asked`

This is the only file that unfolds `queue.Queue.has_sent` and `queue.Queue.is_asked`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Queue

/-- `Queue::has_sent` updates `held.sent` of slot `at_` in place and leaves
every queue cursor unchanged. -/
theorem has_sent_spec {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (q : queue.Queue P) (at_ sent : Usize)
    (hat : at_.val < (slotsIn q.slots).length) :
    ∃ q' : queue.Queue P,
      queue.Queue.has_sent room q at_ sent = ok q' ∧
      let s := (slotsIn q.slots)[at_.val]
      slotsIn q'.slots = (slotsIn q.slots).set at_.val { s with held := { s.held with sent } } ∧
      q'.first = q.first ∧ q'.last = q.last ∧ q'.free = q.free ∧ q'.at_hand = q.at_hand := by
  obtain ⟨s, all_back, x, idx_back, hmut, hidx, _, hx, hwrite⟩ :=
    Room.mut_at hRoom q.slots at_ hat
  let v : memory.Slot MTU := { x with held := { x.held with sent } }
  refine ⟨{ q with slots := all_back (idx_back v) }, ?_, ?_⟩
  · unfold queue.Queue.has_sent
    simp only [hmut, bind_ok, uncurry_apply_pair, hidx, v]
  · refine ⟨?_, rfl, rfl, rfl, rfl⟩
    simpa only [v, hx] using (hwrite v).2.2

/-- `Queue::is_asked` sets `held.is_asked := true` on slot `at_` in place and
leaves every queue cursor unchanged. -/
theorem is_asked_spec {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (q : queue.Queue P) (at_ : Usize)
    (hat : at_.val < (slotsIn q.slots).length) :
    ∃ q' : queue.Queue P,
      queue.Queue.is_asked room q at_ = ok q' ∧
      let s := (slotsIn q.slots)[at_.val]
      slotsIn q'.slots =
        (slotsIn q.slots).set at_.val { s with held := { s.held with is_asked := true } } ∧
      q'.first = q.first ∧ q'.last = q.last ∧ q'.free = q.free ∧ q'.at_hand = q.at_hand := by
  obtain ⟨s, all_back, x, idx_back, hmut, hidx, _, hx, hwrite⟩ :=
    Room.mut_at hRoom q.slots at_ hat
  let v : memory.Slot MTU := { x with held := { x.held with is_asked := true } }
  refine ⟨{ q with slots := all_back (idx_back v) }, ?_, ?_⟩
  · unfold queue.Queue.is_asked
    simp only [hmut, bind_ok, uncurry_apply_pair, hidx, v]
  · refine ⟨?_, rfl, rfl, rfl, rfl⟩
    simpa only [v, hx] using (hwrite v).2.2

end RouterProofs.Queue
