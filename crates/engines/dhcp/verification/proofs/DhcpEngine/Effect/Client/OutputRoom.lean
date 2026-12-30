import FictionetEngineDhcp.Groups.Client_output_room
import DhcpEngine.Effect.Queue.Queued
import DhcpEngine.Effect.Result
import DhcpEngine.Effect.Client.Admission

/-! # `Client::output_room`, the one place proofs read it

Form: the answer (`output_room_eq`), for a queue that holds a list.

`output_room` answers whether the output queue has room for six more
outputs: a queue of fewer than six slots never has. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S)

private theorem output_from_view {c : Client B M O Q V W S} {rows}
    (view : inst.coreconvertAsRefSelf_OutputsSliceOptionOutputInst.as_ref c.outputs.slots = ok rows) :
    Client.output_room asRef cl inst c =
      ok (decide (c.outputs.len.val + 6 ≤ rows.val.length)) := by
  have six : (6#usize).val = 6 := rfl
  have length : (Slice.len rows).val = rows.val.length := by simp
  have used : fictionet_core.queue.Ring.impl.len
      inst.coreconvertAsRefSelf_OutputsSliceOptionOutputInst
      inst.coreconvertAsMutSelf_OutputsSliceOptionOutputInst c.outputs = ok c.outputs.len := rfl
  simp only [Client.output_room, fictionet_core.queue.Ring.capacity, view, bind_ok, used]
  by_cases enough : Slice.len rows ≥ 6#usize
  · have places : 6 ≤ rows.val.length := by have := (UScalar.le_equiv _ _).1 enough; omega
    obtain ⟨left, sub, rest⟩ :=
      ok_of_spec (Usize.sub_spec (x := Slice.len rows) (y := 6#usize) (by omega))
    rw [ite_eq_left enough, sub, bind_ok]
    refine congrArg ok (decide_eq_decide.mpr ?_)
    rw [UScalar.le_equiv]
    omega
  · have places : ¬ 6 ≤ rows.val.length := fun h => enough ((UScalar.le_equiv _ _).2 (by omega))
    rw [ite_eq_right enough]
    simp; omega

/-- The effect lemma of `Client::output_room`. -/
theorem output_room_eq {c : Client B M O Q V W S} {xs : List (Output B)}
    (hq : Queued inst OUT c.outputs xs) :
    Client.output_room asRef cl inst c = ok (decide (xs.length + 6 ≤ OUT)) := by
  obtain ⟨-, rows, view, size, count, -⟩ := hq
  rw [output_from_view asRef cl inst view, size, count]

open DhcpEngineRfc

theorem output_full {c : Client B M O Q V W S}
    (h : Client.output_room asRef cl inst c = ok false) : clShort inst c 6 := by
  have run := h
  rw [Client.output_room] at run
  obtain ⟨places, cap, -⟩ := bind_eq_ok.mp run
  rw [fictionet_core.queue.Ring.capacity] at cap
  obtain ⟨rows, view, -⟩ := bind_eq_ok.mp cap
  rw [output_from_view asRef cl inst view] at h
  exact ⟨rows, view, Nat.lt_of_not_ge (of_decide_eq_false (ok_inj h))⟩

theorem output_free {c : Client B M O Q V W S}
    (h : Client.output_room asRef cl inst c = ok true) : ¬ clShort inst c 6 := by
  rintro ⟨rows, view, short⟩
  rw [output_from_view asRef cl inst view] at h
  exact Nat.not_lt_of_ge (of_decide_eq_true (ok_inj h)) short

/-- An `output_room` that answered `true`: room for six more outputs. -/
theorem output_room_room {c : Client B M O Q V W S} {xs : List (Output B)}
    (hq : Queued inst OUT c.outputs xs) (h : Client.output_room asRef cl inst c = ok true) :
    xs.length + 6 ≤ OUT := by
  rw [output_room_eq asRef cl inst hq] at h
  exact of_decide_eq_true (ok_inj h)

/-- With room for six more outputs, `output_room` answers `true`. -/
theorem output_room_of_room {c : Client B M O Q V W S} {xs : List (Output B)}
    (hq : Queued inst OUT c.outputs xs) (hlen : xs.length + 6 ≤ OUT) :
    Client.output_room asRef cl inst c = ok true := by
  rw [output_room_eq asRef cl inst hq]
  exact congrArg ok (decide_eq_true hlen)

end DhcpEffect
