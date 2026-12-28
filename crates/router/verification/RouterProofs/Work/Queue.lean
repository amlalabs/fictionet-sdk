import FictionetRouterCounted.queue_Queue_new_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import RouterProofs.Inv.Room

/-! # Counted work bounds for `Queue::new`

All other `Queue` operations carry auto-generated `counted_cost` bounds in
`FictionetRouterCounted`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Work

/-- `Queue::new_loop` takes at most `all.length - at_` steps. -/
theorem queue_new_loop_bounded {MTU : Usize}
    (all : Slice (memory.Slot MTU)) (free at_ : Usize) :
    Bounded (Counted.queue.Queue.new_loop all free at_) (all.length - at_.val) := by
  generalize hk : all.length - at_.val = k
  induction k using Nat.strong_induction_on generalizing all free at_ with
  | _ k ih =>
    subst hk
    rw [Counted.queue.Queue.new_loop]
    by_cases hlt : at_.val < all.length
    · have hlt_s : at_ < Slice.len all := by
        show at_.val < (Slice.len all).val
        rw [Slice.len_val]
        exact hlt
      simp only [hlt_s, ↓reduceIte]
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_lift fun p hp => ?_
      rcases p with ⟨s, idx_back⟩
      dsimp only
      obtain ⟨⟨s0, idx0⟩, hidx0, _, hset0⟩ :=
        Library.ok_of_spec (Slice.index_mut_usize_spec all at_ hlt)
      have heq := Library.ok_pair_inj (hp.symm.trans hidx0)
      rcases heq with ⟨rfl, rfl⟩
      refine Bounded.bind_lift fun at1 hat1 => ?_
      have hat1v : at1.val = at_.val + 1 := Library.add_val hat1
      have hlen1 : (idx_back { s with next := free }).length = all.length := by
        simp only [Slice.length, hset0, Slice.set_val_eq, List.length_set]
      have hrec := ih ((idx_back { s with next := free }).length - at1.val) (by omega)
        (idx_back { s with next := free }) at_ at1 rfl
      exact hrec.mono (by omega)
    · have hlt_s : ¬ (at_ < Slice.len all) := by
        show ¬ (at_.val < (Slice.len all).val)
        rw [Slice.len_val]
        exact hlt
      simp only [hlt_s, ↓reduceIte]
      exact Bounded.pure_le _ _

/-- `Queue::new` takes at most `2 + (slotsIn slots).length` steps. -/
theorem queue_new_bounded {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (slots : P) :
    Bounded (Counted.queue.Queue.new room slots) (2 + (slotsIn slots).length) := by
  obtain ⟨all, all_back, hmut, _, hlen, _, _⟩ := Room.change_spec hRoom slots
  have h1v : (1#usize).val = 1 := by decide
  unfold Counted.queue.Queue.new
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.storage_known_sub hmut ?_ (by omega)
  dsimp only
  refine Bounded.bind_sub (queue_new_loop_bounded all queue.END 1#usize)
    (fun p _ _ => by rcases p with ⟨_, _⟩; dsimp only; exact Bounded.pure_le _ _)
    (by omega)

end RouterProofs.Work
