import CoreProofs.Lemmas.Copies
import FictionetNet
import StackProofs.Lemmas.SameVec

/-! # A vector asked of the allocator

`room` is the one function of `net` that asks the allocator, and `places`
fills what it got. Each gives its vector when the allocator gives the room,
and nothing otherwise. What the allocator answers is not known
(`NetModels/TryReserveExact.lean`). -/

open Aeneas Aeneas.Std Result
open Machines.Storage SameVec

set_option autoImplicit false

namespace NetCalls

/-- The allocator gives a new vector room for `n` values of `T`. -/
def Gives (T : Type) (n : Usize) : Prop := alloc.vec.Vec.refused T 0#usize n = none

/-- `run` answers `x` when `P` holds, and nothing otherwise. -/
def GivesWhen {α : Type} (run : Result (Option α)) (P : Prop) (x : α) : Prop :=
  (P ∧ run = ok (some x)) ∨ (¬ P ∧ run = ok none)

namespace GivesWhen

variable {α β : Type} {run : Result (Option α)} {P Q : Prop} {x : α} {y : β}

/-- A step that leaves with nothing when the one before it gave nothing. -/
theorem next {f : Option α → Result (Option β)} (first : GivesWhen run P x) (left : f none = ok none)
    (rest : GivesWhen (f (some x)) Q y) : GivesWhen (do let o ← run; f o) (P ∧ Q) y := by
  rcases first with ⟨p, first⟩ | ⟨p, first⟩ <;> rw [first, bind_ok]
  · rcases rest with ⟨q, rest⟩ | ⟨q, rest⟩
    · exact .inl ⟨⟨p, q⟩, rest⟩
    · exact .inr ⟨fun both => q both.2, rest⟩
  · exact .inr ⟨fun both => p both.1, left⟩

/-- The last step, that always gives. -/
theorem last {f : Option α → Result (Option β)} (first : GivesWhen run P x) (left : f none = ok none)
    (rest : f (some x) = ok (some y)) : GivesWhen (do let o ← run; f o) P y := by
  rcases first with ⟨p, first⟩ | ⟨p, first⟩ <;> rw [first, bind_ok]
  exacts [.inl ⟨p, rest⟩, .inr ⟨p, left⟩]

/-- The same, for a condition that means the same. -/
theorem of_iff (gives : GivesWhen run P x) (same : P ↔ Q) : GivesWhen run Q x := propext same ▸ gives

end GivesWhen

variable {T : Type}

/-- `room`: an empty vector, when the allocator gives the room. -/
theorem room_gives (T : Type) (n : Usize) :
    GivesWhen (fictionet_net.iface.owned.room T n) (Gives T n) (alloc.vec.Vec.new T) := by
  have empty : (alloc.vec.Vec.new T).len = 0#usize := UScalar.eq_of_val_eq (by simp)
  unfold fictionet_net.iface.owned.room alloc.vec.Vec.try_reserve_exact GivesWhen Gives
  rw [empty]
  cases alloc.vec.Vec.refused T 0#usize n <;> simp

/-- `places`: `n` times `value`, when the allocator gives the room. -/
theorem places_gives {clone : core.clone.Clone T} (copies : Copies clone) (n : Usize) (value : T) :
    GivesWhen (fictionet_net.iface.owned.places clone n value) (Gives T n) (same value n) := by
  refine (room_gives T n).last rfl ?_
  obtain ⟨filled, run, vals⟩ := Library.ok_of_spec
    (alloc.vec.Vec.resize_spec clone (alloc.vec.Vec.new T) n value (copies value))
  refine thenOk run (congrArg (fun v => ok (some v)) ?_)
  apply alloc.vec.Vec.ext
  rw [vals]
  simp [same, List.resize]

/-- As many values as asked for. -/
theorem same_vec_len (value : T) (n : Usize) : alloc.vec.Vec.len (same value n) = n :=
  UScalar.eq_of_val_eq (by simp [same])

/-- One more of the value a vector repeats. -/
theorem push_same {value : T} {k n : Usize} (more : k.val < n.val) :
    ∃ k' : Usize, k'.val = k.val + 1 ∧ alloc.vec.Vec.push (same value k) value = ok (same value k') := by
  obtain ⟨k', run, one⟩ := Library.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
  refine ⟨k', one, ?_⟩
  obtain ⟨pushed, run, vals⟩ := Library.ok_of_spec (alloc.vec.Vec.push_spec (same value k) value (by simp [same]; scalar_tac))
  rw [run]
  congr 1
  apply alloc.vec.Vec.ext
  rw [vals]
  simp [same, one, List.replicate_succ']

end NetCalls
