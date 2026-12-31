import BlockProofs.Repeat

/-! # Filling an allocated block returns, including for zero places -/

open Aeneas Aeneas.Std Result
open fictionet_block fictionet_block.block

set_option autoImplicit false

namespace BlockProofs

variable {T A R : Type} {cl : core.clone.Clone T} {value : T}

private theorem push_one (self : Filling T A) (x : T)
    (free : self.written.len.val < self.size.val) :
    ∃ next, Filling.push self x = ok (.Ok (), next) ∧
      next.written.len.val = self.written.len.val + 1 := by
  have lt : self.written.len < self.size := free
  have bound : self.size.val ≤ Usize.max := by scalar_tac
  obtain ⟨v, pushed, eq⟩ := Library.ok_of_spec (alloc.vec.Vec.push_spec self.written x
    (by simpa using free.trans_le bound))
  simp only [Filling.push, room.Room.push, lt, ite_true, pushed, bind_ok, uncurry_apply_pair]
  exact ⟨_, rfl, by simp [eq]⟩

/-- The loop leaves one place, for the original value. -/
private theorem fill_loop (copy : ∃ x, cl.clone value = ok x) (self : Filling T A) (last : Usize)
    (few : self.written.len.val ≤ last.val) (size : self.size.val = last.val + 1) :
    ∃ next, Filling.repeat_loop cl self value last = ok next ∧ next.size.val = next.written.len.val + 1 := by
  rw [Filling.repeat_loop]
  simp only [Filling.len, room.Room.len, bind_ok]
  split
  · obtain ⟨x, clone⟩ := copy
    obtain ⟨next, push, len⟩ := push_one self x (by scalar_tac)
    simp only [clone, push, bind_ok, uncurry_apply_pair]
    exact fill_loop ⟨x, clone⟩ next last (by scalar_tac) (by rw [push_size push, size])
  · exact ⟨self, rfl, by scalar_tac⟩
termination_by last.val - self.written.len.val
decreasing_by scalar_tac

/-- With at most one place free, the last push leaves none, so the block closes. -/
private theorem last_push (self : Filling T A) (few : self.written.len.val ≤ self.size.val)
    (most : self.size.val ≤ self.written.len.val + 1) :
    ∃ b, (do
      let (_, full) ← Filling.push self value
      let v ← room.Room.close full
      ok v) = ok b := by
  by_cases free : self.written.len.val < self.size.val
  · obtain ⟨last, pushed, len⟩ := push_one self value free
    have full : last.written.len = last.size := UScalar.eq_of_val_eq (by rw [len, push_size pushed]; scalar_tac)
    simp only [pushed, bind_ok, uncurry_apply_pair, room.Room.close, full, ite_true]
    exact ⟨_, rfl⟩
  · have full : self.written.len = self.size := UScalar.eq_of_val_eq (by scalar_tac)
    simp only [Filling.push, room.Room.push, room.Room.close, full, lt_irrefl, ite_true, ite_false, bind_ok,
      uncurry_apply_pair]
    exact ⟨_, rfl⟩

private theorem fill (copy : ∃ x, cl.clone value = ok x) (n : Usize) :
    ∃ b, Filling.repeat cl (A := A) ⟨alloc.vec.Vec.new T, n⟩ value = ok b := by
  simp only [Filling.repeat, room.Room.places, lift, bind_ok]
  have before := Usize.checked_sub_bv_spec n 1#usize
  split
  · rename_i none_
    rw [none_] at before
    exact last_push _ (by simp) (by simpa using before.le)
  · rename_i last some_
    rw [some_] at before
    obtain ⟨next, loop, size⟩ := fill_loop copy (⟨alloc.vec.Vec.new T, n⟩ : Filling T A) last (by simp) (by
      dsimp only; scalar_tac)
    simp only [loop, bind_ok]
    exact last_push next (by omega) size.le

/-- One table in a sequence. On refusal the builder stops. On success
the remaining requests, which get a table of the length asked for, determine
the answer. -/
theorem request_length {n : Usize} {a : A} {good : R → Prop}
    {next : core.result.Result (Block T A) core.alloc.AllocError →
      Result (core.result.Result R core.alloc.AllocError)}
    {rest : Bool} (copy : ∃ x, cl.clone value = ok x)
    (more : ∀ b, b.len = n → ∃ r, next (.Ok b) = ok r ∧ (r = .Err () ↔ rest = true) ∧
      ∀ v, r = .Ok v → good v)
    (stop : next (.Err ()) = ok (.Err ()) := by
      simp [Library.result_branch_err, Library.result_residual_same]) :
    ∃ r, (do let b ← Block.repeat cl value n a; next b) = ok r ∧
      (r = .Err () ↔ (room.refused T a n || rest) = true) ∧ ∀ v, r = .Ok v → good v := by
  unfold Block.repeat Filling.new room.Room.new
  cases declined : room.refused T a n
  · obtain ⟨b, filled⟩ := fill (A := A) copy n
    simpa only [Bool.false_eq_true, ite_false, bind_ok, Library.result_branch_ok, filled,
      Bool.false_or] using more b (filling_repeat_len filled)
  · exact ⟨.Err (), by simp [Library.result_branch_err, Library.result_residual_same, stop],
      by simp, by simp⟩

/-- `request_length` when the lengths don't matter. -/
theorem request {n : Usize} {a : A}
    {next : core.result.Result (Block T A) core.alloc.AllocError →
      Result (core.result.Result R core.alloc.AllocError)}
    {rest : Bool} (copy : ∃ x, cl.clone value = ok x)
    (more : ∀ b, ∃ r, next (.Ok b) = ok r ∧ (r = .Err () ↔ rest = true))
    (stop : next (.Err ()) = ok (.Err ()) := by
      simp [Library.result_branch_err, Library.result_residual_same]) :
    ∃ r, (do let b ← Block.repeat cl value n a; next b) = ok r ∧
      (r = .Err () ↔ (room.refused T a n || rest) = true) :=
  (request_length (good := fun _ => True) copy
    (fun b _ => (more b).imp fun _ is_ => ⟨is_.1, is_.2, fun _ _ => trivial⟩) stop).imp
      fun _ is_ => ⟨is_.1, is_.2.1⟩

end BlockProofs
