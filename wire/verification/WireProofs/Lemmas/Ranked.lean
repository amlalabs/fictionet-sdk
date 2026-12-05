module

public import FictionetCore
public import FictionetNetwork
public import WireProofs.Lemmas.Basic

@[expose] public section

/-! # Emptied rows and new `Ranked` heaps

Theorems about the Aeneas translation of `vacate` and of `Ranked::new` in
`network/src/heap.rs`: `vacate` empties the rows it is asked to, and `new`
over memory with room for every id empties every row of `rows` and `times`,
so no id has a time.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic

namespace NetRanked

theorem vacate_loop_unfold {T : Type} (rows : Slice (Option T)) (count at' : Usize) :
    fictionet_network.heap.vacate_loop rows count at' =
      Std.bind (fictionet_network.heap.vacate_loop.body count rows at') (fun r =>
        match r with
        | cont x => fictionet_network.heap.vacate_loop x.1 count x.2
        | done x => ok x) := by
  unfold fictionet_network.heap.vacate_loop
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with ⟨a, b⟩ | x <;> rfl

/-- The loop empties rows `at'` up to `count` and leaves the others. -/
theorem vacate_loop_spec {T : Type} (count : Usize) :
    ∀ (n : Nat) (rows : Slice (Option T)) (at' : Usize), count.val - at'.val = n →
      at'.val ≤ count.val → count.val ≤ rows.val.length →
      fictionet_network.heap.vacate_loop rows count at' ⦃ r =>
        r.val.length = rows.val.length ∧
        ∀ i : Nat, r.val[i]? = if at'.val ≤ i ∧ i < count.val then some none else rows.val[i]? ⦄ := by
  intro n
  induction n with
  | zero =>
    intro rows at' hn hle hc
    rw [vacate_loop_unfold]
    simp only [fictionet_network.heap.vacate_loop.body]
    have hge : ¬ at' < count := by scalar_tac
    simp only [hge, ↓reduceIte, bind_ok, spec_ok]
    exact ⟨by simp, fun i => by rw [iteF (by omega)]⟩
  | succ n ih =>
    intro rows at' hn hle hc
    rw [vacate_loop_unfold]
    simp only [fictionet_network.heap.vacate_loop.body]
    have hlt : at' < count := by scalar_tac
    have hb : at'.val < rows.val.length := by omega
    simp only [hlt, ↓reduceIte]
    step as ⟨ob, ho, hback⟩
    obtain ⟨o, back⟩ := ob
    simp only at ho hback ⊢
    step as ⟨at1, hat1⟩
    subst hback
    apply WP.spec_mono (ih (rows.set at' none) at1 (by omega) (by omega)
      (by simp [Slice.set_val_eq]; omega))
    intro r ⟨hl, hr⟩
    refine ⟨by rw [hl]; simp [Slice.set_val_eq], fun i => ?_⟩
    rw [hr i, Slice.set_val_eq, List.getElem?_set]
    by_cases hi : at'.val = i
    · subst hi
      simp [show at'.val < rows.val.length by omega, show ¬ at1.val ≤ at'.val by omega]
      omega
    · by_cases h1 : at1.val ≤ i ∧ i < count.val
      · rw [iteT h1, iteT ⟨by omega, h1.2⟩]
      · rw [iteF h1, iteF hi]
        by_cases h2 : at'.val ≤ i ∧ i < count.val
        · omega
        · rw [iteF h2]

/-- `vacate` empties the first `count` rows, or refuses and changes nothing
when there are fewer. -/
theorem vacate_spec {T : Type} (rows : Slice (Option T)) (count : Usize) :
    fictionet_network.heap.vacate rows count ⦃ r =>
      (r.1 = decide (count.val ≤ rows.val.length)) ∧ r.2.val.length = rows.val.length ∧
      ∀ i : Nat, r.2.val[i]? = if r.1 ∧ i < count.val then some none else rows.val[i]? ⦄ := by
  unfold fictionet_network.heap.vacate
  dsimp only
  split
  · rename_i hlt
    have : rows.val.length < count.val := by scalar_tac
    simp only [spec_ok]
    refine ⟨by simp; omega, by simp, fun i => ?_⟩
    simp
  · rename_i hge
    have hge' : count.val ≤ rows.val.length := by scalar_tac
    step with vacate_loop_spec count _ rows 0#usize rfl (by simp) hge' as ⟨r, hl, hr⟩
    refine ⟨by simp; omega, hl, fun i => ?_⟩
    rw [hr i]
    simp

/-- The `Ranked` of the network, over memory given as slices. -/
abbrev Rk := fictionet_network.heap.Ranked (Slice Usize) (Slice (Option Usize)) (Slice (Option U128))

/-- Every row of a list is empty. -/
def Empty {T : Type} (l : List (Option T)) : Prop := ∀ i : Nat, l[i]? = none ∨ l[i]? = some none

/-- `new` refuses memory with fewer rows than ids, and otherwise empties
every row of `rows` and `times`, with no id in the heap. -/
theorem new_spec (order : Slice Usize) (rows : Slice (Option Usize)) (times : Slice (Option U128))
    (ids : Usize) :
    fictionet_network.heap.Ranked.new (asRef _) (asMut _) (asRef _) (asMut _) (asRef _) (asMut _)
      order rows times ids ⦃ r =>
      (r.isSome ↔ ids.val ≤ order.val.length ∧ ids.val ≤ rows.val.length ∧
        ids.val ≤ times.val.length) ∧
      ∀ x : Rk, r = some x → x.len.val = 0 ∧ x.order = order ∧
        x.rows.val.length = rows.val.length ∧ x.times.val.length = times.val.length ∧
        Empty x.rows.val ∧ Empty x.times.val ⦄ := by
  unfold fictionet_network.heap.Ranked.new
  simp only [asRef_ok, bind_ok]
  split
  · rename_i hlt
    have : order.val.length < ids.val := by scalar_tac
    simp only [spec_ok]
    refine ⟨by simp; omega, fun x e => by cases e⟩
  · rename_i hge
    have hge' : ids.val ≤ order.val.length := by scalar_tac
    unfold fictionet_network.heap.Ranked.clear_all
    simp only [asMut_ok, bind_ok]
    step with vacate_spec rows (Slice.len rows) as ⟨v1, hb, hl1, hr1⟩
    rcases v1 with ⟨b, rows1⟩
    simp only at hb hl1 hr1 ⊢
    step with vacate_spec times (Slice.len times) as ⟨v2, hb1, hl2, hr2⟩
    rcases v2 with ⟨b1, times1⟩
    simp only at hb1 hl2 hr2 ⊢
    have hbt : b = true := by rw [hb]; simp
    have hbt1 : b1 = true := by rw [hb1]; simp
    subst hbt hbt1
    have e1 : ∀ i : Nat, rows1.val[i]? = none ∨ rows1.val[i]? = some none := by
      intro i
      rw [hr1 i]
      by_cases hi : i < rows.val.length
      · right; simp [Slice.len, hi]
      · left; simp [Slice.len, hi]
    have e2 : ∀ i : Nat, times1.val[i]? = none ∨ times1.val[i]? = some none := by
      intro i
      rw [hr2 i]
      by_cases hi : i < times.val.length
      · right; simp [Slice.len, hi]
      · left; simp [Slice.len, hi]
    have hlen1 : (Slice.len rows).val = rows.val.length := Slice.len_val rows
    have hlen2 : (Slice.len times).val = times.val.length := Slice.len_val times
    simp only [uncurry_apply_pair, Bool.and_true, bind_ok]
    by_cases hok : ids.val ≤ rows.val.length ∧ ids.val ≤ times.val.length
    · have c1 : decide (ids ≤ Slice.len rows) = true := by simp; scalar_tac
      have c2 : decide (ids ≤ Slice.len times) = true := by simp; scalar_tac
      simp only [c1, c2, Bool.and_self, ↓reduceIte, spec_ok]
      refine ⟨by simp; omega, fun x e => ?_⟩
      cases e
      exact ⟨rfl, rfl, hl1, hl2, e1, e2⟩
    · have c : (decide (ids ≤ Slice.len rows) && decide (ids ≤ Slice.len times)) = false := by
        rw [Bool.and_eq_false_iff]
        by_cases h1 : ids.val ≤ rows.val.length
        · right; simp; scalar_tac
        · left; simp; scalar_tac
      simp only [c, Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨by simp; omega, fun x e => by cases e⟩

#print axioms vacate_spec
#print axioms new_spec

end NetRanked
