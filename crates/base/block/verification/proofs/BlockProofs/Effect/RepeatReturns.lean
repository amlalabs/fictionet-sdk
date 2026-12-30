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

/-- The loop leaves at most one place for the original value. -/
private theorem fill_loop (copy : ∃ x, cl.clone value = ok x)
    (self : Filling T A) (left : Usize)
    (count : self.written.len.val + left.val = self.size.val) :
    ∃ next, Filling.repeat_loop cl self value left = ok next ∧
      next.written.len.val ≤ next.size.val ∧ next.size.val ≤ next.written.len.val + 1 := by
  rw [Filling.repeat_loop]
  split
  · rename_i more
    obtain ⟨x, clone⟩ := copy
    obtain ⟨next, push, len⟩ := push_one self x (by scalar_tac)
    obtain ⟨n, sub, eq⟩ := Library.ok_of_spec (Usize.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
    simp only [clone, push, sub, bind_ok, uncurry_apply_pair]
    apply fill_loop ⟨x, clone⟩ next n
    rw [push_size push, len]
    scalar_tac
  · exact ⟨self, rfl, by omega, by scalar_tac⟩
termination_by left.val
decreasing_by scalar_tac

private theorem fill (copy : ∃ x, cl.clone value = ok x) (n : Usize) :
    ∃ b, Filling.repeat cl (A := A) ⟨alloc.vec.Vec.new T, n⟩ value = ok b := by
  let start : Filling T A := ⟨alloc.vec.Vec.new T, n⟩
  have zero : start.written.len = 0#usize := rfl
  obtain ⟨left, sub, eq⟩ := Library.ok_of_spec (Usize.sub_spec (x := n) (y := start.written.len)
    (by rw [zero]; scalar_tac))
  obtain ⟨next, loop, lo, hi⟩ := fill_loop copy start left (by
    change _ = n.val
    rw [zero] at eq ⊢
    scalar_tac)
  change ∃ b, Filling.repeat cl start value = ok b
  have push : ∃ r last, Filling.push next value = ok (r, last) ∧ last.written.len = last.size := by
    by_cases free : next.written.len < next.size
    · obtain ⟨last, pushed, len⟩ := push_one next value free
      refine ⟨_, _, pushed, UScalar.eq_of_val_eq ?_⟩
      rw [len, push_size pushed]; scalar_tac
    · exact ⟨.Err value, next, by simp [Filling.push, room.Room.push, free],
        UScalar.eq_of_val_eq (by scalar_tac)⟩
  obtain ⟨_, last, pushed, full⟩ := push
  have places : room.Room.places start = ok n := rfl
  simp only [Filling.repeat, places, Filling.len, room.Room.len, sub, loop, pushed, bind_ok,
    uncurry_apply_pair, room.Room.close, full, ite_true]
  exact ⟨_, rfl⟩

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
