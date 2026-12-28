import FictionetRouter.Groups.queue_Queue_new_loop
import CoreProofs.Lemmas.Loop.For
import RouterProofs.Inv.Room
import RouterProofs.Inv.Queue

/-! # Effect of `Queue::new`

This is the only file that unfolds `queue.Queue.new_loop` and `queue.Queue.new`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Queue

/-- `Queue::new_loop` prepends slots `at_ .. all.length` onto the free chain
`xs`, preserving `all.length` and keeping every index in the resulting free
chain within `1 .. all.length`. -/
theorem new_loop_spec {MTU : Usize} (all : Slice (memory.Slot MTU)) (free at_ : Usize)
    (xs : List Nat) (hat1 : 1 ≤ at_.val) (hat_le : at_.val ≤ all.length)
    (hxs : Chain all.val free xs) (hnd : xs.Nodup)
    (hlt : ∀ i ∈ xs, 1 ≤ i ∧ i < at_.val) :
    ∃ (all' : Slice (memory.Slot MTU)) (free' : Usize) (ys : List Nat),
      queue.Queue.new_loop all free at_ = ok (all', free') ∧
      all'.length = all.length ∧
      Chain all'.val free' ys ∧ ys.Nodup ∧
      (∀ i ∈ ys, 1 ≤ i ∧ i < all.length) := by
  generalize hk : all.length - at_.val = k
  induction k generalizing all free at_ xs with
  | zero =>
    have hge : ¬ (at_ < Slice.len all) := by
      show ¬ (at_.val < (Slice.len all).val)
      rw [Slice.len_val]
      omega
    refine ⟨all, free, xs, ?_, rfl, hxs, hnd, ?_⟩
    · rw [queue.Queue.new_loop]
      simp only [hge, ↓reduceIte]
    · intro i hi
      have := hlt i hi
      omega
  | succ k ih =>
    have hlt_len : at_.val < all.length := by omega
    have hlt_s : at_ < Slice.len all := by
      show at_.val < (Slice.len all).val
      rw [Slice.len_val]
      exact hlt_len
    obtain ⟨⟨s, idx_back⟩, hidx, _, hset⟩ :=
      Library.ok_of_spec (Slice.index_mut_usize_spec all at_ hlt_len)
    obtain ⟨at1, hat1_ok, hat1v⟩ := Loop.loopIndex_next at_ (Slice.len all) (by
      rw [Slice.len_val]; exact hlt_len)
    let all1 := idx_back { s with next := free }
    have hall1_val : all1.val = all.val.set at_.val { s with next := free } := by
      simp only [all1, hset, Slice.set_val_eq]
    have hall1_len : all1.length = all.length := by
      simp only [Slice.length, hall1_val, List.length_set]
    have hnot : at_.val ∉ xs := fun hmem => by
      have := (hlt at_.val hmem).2
      omega
    have htail1 : Chain all1.val free xs := by
      rw [hall1_val]
      exact chain_set_of_not_mem hxs hnot
    have hlt1 : at_.val < all1.val.length := by
      rw [← Slice.length, hall1_len]
      exact hlt_len
    have hxs1 : Chain all1.val at_ (at_.val :: xs) := by
      refine .cons hlt1 ?_
      have hget : (all1.val[at_.val]'hlt1).next = free := by
        simp only [hall1_val, List.getElem_set_self (by simpa only [List.length_set] using hlt_len)]
      rw [hget]
      exact htail1
    have hnd1 : (at_.val :: xs).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
    have hlt_xs1 : ∀ i ∈ at_.val :: xs, 1 ≤ i ∧ i < at1.val := by
      intro i hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hmem
      · omega
      · have := hlt i hmem
        omega
    obtain ⟨all', free', ys, hrun, hlen', hchain', hnd', hlt'⟩ :=
      ih all1 at_ at1 (at_.val :: xs) (by omega) (by omega) hxs1 hnd1 hlt_xs1 (by omega)
    refine ⟨all', free', ys, ?_, hlen'.trans hall1_len, hchain', hnd', ?_⟩
    · rw [queue.Queue.new_loop]
      simp only [hlt_s, ↓reduceIte, hidx, bind_ok, hat1_ok]
      exact hrun
    · intro i hi
      have := hlt' i hi
      omega

/-- `Queue::new` succeeds for any container of at least two slots and produces a
valid empty queue with no slot lent to the `Net`. -/
theorem new_spec {P : Type} {MTU : Usize}
    {room : room.Room P (memory.Slot MTU)} {slotsIn : P → List (memory.Slot MTU)}
    (hRoom : Keeps room slotsIn) (slots : P) (hlen : 2 ≤ (slotsIn slots).length) :
    ∃ (q : queue.Queue P) (free : List Nat),
      queue.Queue.new room slots = ok q ∧
      (slotsIn q.slots).length = (slotsIn slots).length ∧
      Valid slotsIn q none [] free := by
  obtain ⟨all, all_back, hmut, hall, hall_len, hall_lenVal, hback⟩ := Room.change_spec hRoom slots
  have hend : all.val.length ≤ queue.END.val := by
    have hmax : queue.END.val = Usize.max := by
      unfold queue.END core.num.Usize.MAX
      rfl
    rw [hmax, hall, ← hall_lenVal]
    have := (Slice.len all).hBounds
    scalar_tac
  have hchain0 : Chain all.val queue.END [] := .nil hend
  obtain ⟨all', free', ys, hloop, hlen', hchain', hnd', hlt'⟩ :=
    new_loop_spec all queue.END 1#usize [] (by decide) (by
      have : (1#usize).val = 1 := by decide
      omega) hchain0 List.nodup_nil (fun _ h => nomatch h)
  let q : queue.Queue P :=
    { slots := all_back all'
      first := queue.END
      last := queue.END
      free := free'
      at_hand := 0#usize }
  have hslots_eq : slotsIn q.slots = all'.val := hback all' hlen'
  have hq_len : (slotsIn q.slots).length = (slotsIn slots).length := by
    rw [hslots_eq]
    simpa only [Slice.length, hall_len] using hlen'
  have hend' : (slotsIn q.slots).length ≤ queue.END.val := by
    rw [hq_len, ← hall_len]
    simpa only [Slice.length] using hend
  refine ⟨q, ys, ?_, hq_len, ?_⟩
  · unfold queue.Queue.new
    simp only [hmut, bind_ok, uncurry_apply_pair, hloop, q]
  · have hq_ah : q.at_hand.val = 0 := by show (0#usize).val = 0; decide
    refine
      { len_ge_two := by omega
        at_hand_lt := by omega
        wait_chain := .nil hend'
        wait_last := hend'
        free_chain := by rw [hslots_eq]; exact hchain'
        wait_nodup := List.nodup_nil
        free_nodup := hnd'
        disjoint_wf := fun _ h => nomatch h
        at_hand_not_wait := fun h => nomatch h
        at_hand_not_free := fun h => by
          have := (hlt' _ h).1
          omega
        read_lt := fun _ h => nomatch h
        read_not_wait := fun _ h => nomatch h
        read_not_free := fun _ h => nomatch h
        read_ne_at_hand := fun _ h => nomatch h }

end RouterProofs.Queue
