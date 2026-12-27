module

public import WireProofs.Lemmas.Ranked
public import WireProofs.Effect.Heap.Ops
import all FictionetNetwork.Groups.heap_Ranked
import all FictionetNetwork.Groups.heap_Ranked_new
import all FictionetNetwork.Groups.heap_Ranked_clear_all

@[expose] public section

/-! # Effect lemma for `Ranked::new`

`new_spec` states the effect of `Ranked::new` in `network/src/heap.rs`: it
refuses memory with fewer rows than ids, and otherwise empties `rows` and
`times` with `len = 0` (`RankedNewPost`).
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic

namespace NetRanked

/-- `new` refuses memory with fewer rows than ids, and otherwise empties
every row of `rows` and `times`, with no id in the heap. -/
theorem new_spec (order : Slice Usize) (rows : Slice (Option Usize)) (times : Slice (Option U128))
    (ids : Usize) :
    fictionet_network.heap.Ranked.new (asRef _) (asMut _) (asRef _) (asMut _) (asRef _) (asMut _)
      order rows times ids ⦃ r =>
      (r.isSome ↔ ids.val ≤ order.val.length ∧ ids.val ≤ rows.val.length ∧
        ids.val ≤ times.val.length) ∧
      ∀ x : Rk, r = some x → RankedNewPost order rows times x ⦄ := by
  unfold fictionet_network.heap.Ranked.new
  simp only [asRef_ok, bind_ok]
  split
  · rename_i hlt
    have : order.val.length < ids.val := by scalar_tac
    simp only [spec_ok]
    exact ⟨by simp; omega, fun _ e => by cases e⟩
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
      exact
        { len_zero := rfl
          order_eq := rfl
          rows_len := hl1
          times_len := hl2
          rows_empty := e1
          times_empty := e2 }
    · have c : (decide (ids ≤ Slice.len rows) && decide (ids ≤ Slice.len times)) = false := by
        rw [Bool.and_eq_false_iff]
        by_cases h1 : ids.val ≤ rows.val.length
        · right; simp; scalar_tac
        · left; simp; scalar_tac
      simp only [c, Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨by simp; omega, fun _ e => by cases e⟩

end NetRanked
