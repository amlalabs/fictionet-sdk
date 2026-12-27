module
public import Http1Engine.Effect.Core.Queue
public import Library
import all FictionetCore.Groups.queue_Queue_push
@[expose] public section

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody

theorem usize_zero_add (x : Usize) : 0#usize + x = ok x := by
  obtain ⟨r, eq, val⟩ := Library.ok_of_spec
    (UScalar.add_spec (x := 0#usize) (y := x) (by scalar_tac))
  have hr : r = x := UScalar.eq_of_val_eq (by simpa using val)
  simpa [hr] using eq

/-- Pushing into an empty queue at its initial slot succeeds when a slot is
available. The queue returned is the one produced by the actual push. -/
theorem push_first {T : Type _} {N : Usize} (q : fictionet_core.queue.Queue T N) (item : T)
    (head : q.head = 0#usize) (len : q.len = 0#usize) (nonempty : 0 < N.val) :
    ∃ q', fictionet_core.queue.Queue.push q item = ok (.Ok (), q') ∧ Pushed q q' [item] := by
  have inside : 0 < q.slots.val.length := by simpa using nonempty
  let current := q.slots.val[0]
  have currentRead : q.slots.val[(0#usize).val]? = some current :=
    List.getElem?_eq_getElem inside
  have slotRead := array_index_mut_usize_of_getElem? q.slots 0#usize current currentRead
  let previous := q.slots.set 0#usize current
  let slots := previous.set 0#usize (some item)
  have inBounds : (0#usize).val < previous.val.length := by
    simpa [previous] using nonempty
  have atZero : previous.val[(0#usize).val]? = some (previous.val[(0#usize).val]'inBounds) :=
    List.getElem?_eq_getElem inBounds
  have slotsUpdate : Array.update previous 0#usize (some item) = ok slots := by
    unfold Array.update
    rw [Array.getElem?_Usize_eq, atZero]
    rfl
  let q' := { q with slots := slots, len := 1#usize }
  have room : N - 0#usize = ok N := by
    obtain ⟨r, hr, hv⟩ := Library.ok_of_spec
      (UScalar.sub_spec (x := N) (y := 0#usize) (by scalar_tac))
    have eq : r = N := UScalar.eq_of_val_eq (by simpa using hv)
    simpa [eq] using hr
  have bound : 0#usize < N := (UScalar.lt_equiv _ _).mpr nonempty
  have push : fictionet_core.queue.Queue.push q item = ok (.Ok (), q') := by
    unfold fictionet_core.queue.Queue.push
    simp only [head, len, not_le_of_gt bound, ↓reduceIte, room, bind_ok,
      bound, usize_zero_add, slotRead, uncurry_apply_pair, massert]
    rw [show Array.update (q.slots.set 0#usize current) 0#usize (some item) = ok slots from slotsUpdate]
    simp [q', head]
  refine ⟨q', push, ?_⟩
  rcases push_ok q item (.Ok (), q') push with full | queued
  · have impossible := full.1
    rw [len] at impossible
    exact False.elim (by simp at impossible; omega)
  · exact queued.2.2

end Http1EngineLengthBody
