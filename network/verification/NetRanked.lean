module

public import FictionetCore
public import FictionetNetwork
public import NetBasic

@[expose] public section

/-! # Ranked heaps

Theorems about the Aeneas translation of `Ranked` in `network/src/heap.rs`,
one per translated function. So far: `new`, which gives every id no key.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic

namespace NetRanked

variable {K : Type}

theorem new_loop_unfold (ids : Usize) (rows : alloc.vec.Vec (Option Usize))
    (keys : alloc.vec.Vec (Option K)) :
    fictionet_network.heap.Ranked.new_loop ids rows keys = Std.bind (fictionet_network.heap.Ranked.new_loop.body ids rows keys) (fun r =>
      match r with
      | cont x => fictionet_network.heap.Ranked.new_loop ids x.1 x.2
      | done x => ok x) := by
  unfold fictionet_network.heap.Ranked.new_loop
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with ⟨a, b⟩ | x <;> rfl

theorem new_loop_spec (ids : Usize) :
    ∀ (n m : Nat) (rows : alloc.vec.Vec (Option Usize)) (keys : alloc.vec.Vec (Option K)),
      ids.val - m = n → m ≤ ids.val → rows.val = List.replicate m none →
      keys.val = List.replicate m none →
      fictionet_network.heap.Ranked.new_loop ids rows keys ⦃ r =>
        r.1.val = List.replicate ids.val none ∧ r.2.val = List.replicate ids.val none ⦄ := by
  intro n
  induction n with
  | zero =>
    intro m rows keys hn hm hr hk
    rw [new_loop_unfold]
    simp only [fictionet_network.heap.Ranked.new_loop.body]
    have hlen : (alloc.vec.Vec.len rows).val = m := by simp [hr]
    split
    · rename_i hlt
      have : m < ids.val := by scalar_tac
      omega
    · simp only [bind_ok, spec_ok]
      have : m = ids.val := by omega
      subst this
      exact ⟨hr, hk⟩
  | succ n ih =>
    intro m rows keys hn hm hr hk
    rw [new_loop_unfold]
    simp only [fictionet_network.heap.Ranked.new_loop.body]
    have hlen : (alloc.vec.Vec.len rows).val = m := by simp [hr]
    split
    · rename_i hlt
      have hlt' : m < ids.val := by scalar_tac
      have hroom : rows.val.length < Usize.max := by
        rw [hr, List.length_replicate]; scalar_tac
      step with alloc.vec.Vec.push_spec rows none hroom as ⟨rows1, hr1⟩
      have hroomk : keys.val.length < Usize.max := by
        rw [hk, List.length_replicate]; scalar_tac
      step with alloc.vec.Vec.push_spec keys none hroomk as ⟨keys1, hk1⟩
      apply ih (m + 1) rows1 keys1 (by omega) (by omega)
      · rw [hr1, hr, List.replicate_succ']
      · rw [hk1, hk, List.replicate_succ']
    · rename_i hge
      have : ¬ m < ids.val := by scalar_tac
      omega

/-- `new` gives each of the ids `0..ids` no key, and the heap is empty. -/
theorem new_spec (copy : core.marker.Copy K) (inst : fictionet_network.heap.Before K) (ids : Usize) :
    fictionet_network.heap.Ranked.new copy inst ids ⦃ r => r.len.val = 0 ∧ r.order.val = [] ∧
      r.rows.val = List.replicate ids.val none ∧ r.keys.val = List.replicate ids.val none ⦄ := by
  unfold fictionet_network.heap.Ranked.new
  step with new_loop_spec ids (ids.val - 0) 0 (alloc.vec.Vec.new (Option Usize))
    (alloc.vec.Vec.new (Option K)) rfl (Nat.zero_le _) (by simp) (by simp) as ⟨rows, keys, hr, hk⟩
  exact ⟨rfl, rfl, hr, hk⟩

#print axioms new_spec

end NetRanked
