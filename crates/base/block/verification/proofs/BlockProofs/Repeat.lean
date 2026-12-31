import CoreProofs.Lemmas.Loop.Admissible
import FictionetBlock.Groups.block_Block_repeat
import Library

/-! # `Block::repeat` gives as many values as it is asked for, or is refused -/

open Aeneas Aeneas.Std Result
open fictionet_block fictionet_block.block

set_option autoImplicit false

namespace BlockProofs

variable {T A R : Type}

/-- `push` keeps the number of places. -/
theorem push_size {self self' : Filling T A} {value : T} {r : core.result.Result Unit T}
    (run : Filling.push self value = ok (r, self')) : self'.size = self.size := by
  unfold Filling.push room.Room.push at run
  split at run
  · obtain ⟨⟨_, _⟩, pushed, run⟩ := Library.bind_eq_ok.mp run
    obtain ⟨_, -, pushed⟩ := Library.bind_eq_ok.mp pushed
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj pushed
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    rfl
  · simp only [Std.bind_ok, uncurry_apply_pair] at run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    rfl

/-- The loop of `repeat` keeps the number of places. -/
theorem repeat_loop_size {cl : core.clone.Clone T} {value : T} {last : Usize} : ∀ (self : Filling T A) (r : room.Room T A),
    Filling.repeat_loop cl self value last = ok r → r.size = self.size := by
  apply Filling.repeat_loop.fixpoint_induct cl value last
    (motive := fun again => ∀ (self : Filling T A) (r : room.Room T A), again self = ok r → r.size = self.size)
  · exact Loop.answers_admissible1 fun (self : Filling T A) (r : room.Room T A) => r.size = self.size
  intro again step self r run
  dsimp only at run
  obtain ⟨_, -, run⟩ := Library.bind_eq_ok.mp run
  split at run
  · obtain ⟨_, -, run⟩ := Library.bind_eq_ok.mp run
    obtain ⟨⟨_, _⟩, push, run⟩ := Library.bind_eq_ok.mp run
    exact (step _ _ run).trans (push_size push)
  · rw [← Library.ok_inj run]

/-- A `Filling` that `repeat` closes gives as many values as it has places. -/
theorem filling_repeat_len {cl : core.clone.Clone T} {self : Filling T A} {value : T} {b : Block T A}
    (run : Filling.repeat cl self value = ok b) : b.len = self.size := by
  have closed {filled : Filling T A} (size : filled.size = self.size)
      (run : (do
        let (_, full) ← Filling.push filled value
        let v ← room.Room.close full
        ok v) = ok b) : b.len = self.size := by
    obtain ⟨⟨_, _⟩, push, run⟩ := Library.bind_eq_ok.mp run
    obtain ⟨_, close, run⟩ := Library.bind_eq_ok.mp run
    obtain rfl := Library.ok_inj run
    unfold room.Room.close at close
    split at close
    · rename_i full
      rw [← Library.ok_inj close]
      exact full.trans ((push_size push).trans size)
    · simp at close
  unfold Filling.repeat at run
  obtain ⟨_, -, run⟩ := Library.bind_eq_ok.mp run
  obtain ⟨_, -, run⟩ := Library.bind_eq_ok.mp run
  split at run
  · exact closed rfl run
  · obtain ⟨_, loop, run⟩ := Library.bind_eq_ok.mp run
    exact closed (repeat_loop_size _ _ loop) run

/-- After `Block::repeat` a function goes on with a refusal, or with a block of
the length asked for. -/
theorem after_repeat {cl : core.clone.Clone T} {value : T} {places : Usize} {allocator : A}
    {next : core.result.Result (Block T A) core.alloc.AllocError → Result R} {r : R}
    (run : (do let b ← Block.repeat cl value places allocator; next b) = ok r) :
    next (.Err ()) = ok r ∨ ∃ b, b.len = places ∧ next (.Ok b) = ok r := by
  unfold Block.repeat Filling.new room.Room.new at run
  split at run
  · simp only [Std.bind_ok, Library.result_branch_err, Library.result_residual_same] at run
    exact .inl run
  · simp only [Std.bind_ok, Library.result_branch_ok] at run
    obtain ⟨_, inner, run⟩ := Library.bind_eq_ok.mp run
    obtain ⟨b, filled, inner⟩ := Library.bind_eq_ok.mp inner
    rw [← Library.ok_inj inner] at run
    exact .inr ⟨b, filling_repeat_len filled, run⟩

end BlockProofs
