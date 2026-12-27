import FictionetEngineDns
import CoreProofs.Lemmas.Loop.For
import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Lib.Bind

/-! # `Slots::find_from`, the one place proofs read it

The position of the first entry from position `from` on that the row test
picks, or the count. An entry is picked when its position and its slot are
inside the table and its row passes (`picks`). For a test that answers `p`
on every row, the call answers `findFrom s p from` (`find_from_effect`);
this file is the only one that unfolds `slots.Slots.find_from`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib
open Loop

set_option autoImplicit false

namespace DnsEffect.Slots

variable {T K : Type} {N : Usize}

/-- The row of the entry at position `i`, when its position and slot are in the table. -/
def entryAt (s : slots.Slots T N) (i : Nat) : Option T :=
  if i < N.val then s.rows.val[(s.order.val.getD i 0#u16).val]? else none

/-- The entry at position `i` is one `p` picks. -/
def picks (s : slots.Slots T N) (p : T → Bool) (i : Nat) : Bool := (entryAt s i).any p

/-- The first position from `from` on, below the count, that `p` picks, or the count. -/
def findFrom (s : slots.Slots T N) (p : T → Bool) (from_ : Nat) : Nat :=
  if from_ ≤ s.count.val then
    from_ + (List.range' from_ (s.count.val - from_)).findIdx (picks s p)
  else s.count.val

private theorem loop_spec (inst : table.Test K T) (s : slots.Slots T N) (test : K) (p : T → Bool)
    (htest : ∀ x ∈ s.rows.val, inst.test test x = ok (p x)) (at_ : Usize) :
    ∃ r, slots.Slots.find_from_loop inst s test at_ = ok r ∧ r.val = findFrom s p at_.val := by
  unfold slots.Slots.find_from_loop
  by_cases hc : at_ < s.count
  · have hcv : at_.val < s.count.val := hc
    obtain ⟨at1, hat1, hv⟩ := loopIndex_next at_ s.count hcv
    obtain ⟨r, hr, hrv⟩ := loop_spec inst s test p htest at1
    have hnext : findFrom s p at_.val =
        if picks s p at_.val then at_.val else findFrom s p (at_.val + 1) := by
      unfold findFrom
      simp only [show at_.val ≤ s.count.val by omega, show at_.val + 1 ≤ s.count.val by omega,
        ↓reduceIte, range_from_cons _ _ hcv, List.findIdx_cons]
      split <;> omega
    rw [hv] at hrv
    by_cases hn : at_ < N
    · have hnv : at_.val < N.val := hn
      have hl : at_.val < s.order.val.length := by rw [s.order.property]; exact hnv
      have hidx : Array.index_usize s.order at_ = ok (s.order.val[at_.val]'hl) := by
        simp [Array.index_usize, List.getElem?_eq_getElem hl]
      have hget : s.order.val.getD at_.val 0#u16 = s.order.val[at_.val]'hl := by
        simp [List.getD, List.getElem?_eq_getElem hl]
      have hcast : (UScalar.cast .Usize (s.order.val[at_.val]'hl)).val =
          (s.order.val[at_.val]'hl).val := by scalar_tac
      by_cases hs : UScalar.cast .Usize (s.order.val[at_.val]'hl) < N
      · have hsv : (s.order.val[at_.val]'hl).val < N.val := by
          have : (UScalar.cast .Usize (s.order.val[at_.val]'hl)).val < N.val := hs
          omega
        have hrl : (s.order.val[at_.val]'hl).val < s.rows.val.length := by
          rw [s.rows.property]; exact hsv
        have hrow : Array.index_usize s.rows (UScalar.cast .Usize (s.order.val[at_.val]'hl)) =
            ok (s.rows.val[(s.order.val[at_.val]'hl).val]'hrl) := by
          simp [Array.index_usize, hcast, List.getElem?_eq_getElem hrl]
        have hmem : s.rows.val[(s.order.val[at_.val]'hl).val]'hrl ∈ s.rows.val :=
          List.getElem_mem hrl
        have hpick : picks s p at_.val = p (s.rows.val[(s.order.val[at_.val]'hl).val]'hrl) := by
          unfold picks entryAt
          simp [hnv, List.getElem?_eq_getElem hrl]
        cases hb : p (s.rows.val[(s.order.val[at_.val]'hl).val]'hrl)
        · refine ⟨r, ?_, by rw [hnext, hpick, hb, hrv]; rfl⟩
          simp [hc, hn, hidx, lift, hsv, hrow, htest _ hmem, hb, hat1, hr]
        · refine ⟨at_, ?_, by rw [hnext, hpick, hb]; rfl⟩
          simp [hc, hn, hidx, lift, hsv, hrow, htest _ hmem, hb]
      · have hsv : ¬ (s.order.val[at_.val]'hl).val < N.val := by
          intro h2; apply hs; show (UScalar.cast .Usize (s.order.val[at_.val]'hl)).val < N.val
          omega
        have hnone : s.rows.val[(s.order.val[at_.val]'hl).val]? = none :=
          List.getElem?_eq_none_iff.mpr (by rw [s.rows.property]; omega)
        have hpick : picks s p at_.val = false := by
          unfold picks entryAt
          simp [hnv, hnone]
        refine ⟨r, ?_, by rw [hnext, hpick, hrv]; rfl⟩
        simp [hc, hn, hidx, lift, hsv, hat1, hr]
    · have hpick : picks s p at_.val = false := by
        unfold picks entryAt
        simp [show ¬ at_.val < N.val from hn]
      refine ⟨r, ?_, by rw [hnext, hpick, hrv]; rfl⟩
      simp [hc, hn, hat1, hr]
  · have hcv : s.count.val ≤ at_.val := by scalar_tac
    refine ⟨s.count, by simp [hc], ?_⟩
    unfold findFrom
    split
    · rw [show s.count.val - at_.val = 0 by omega]; simp; omega
    · rfl
termination_by s.count.val - at_.val
decreasing_by all_goals omega

/-- The effect of `Slots::find_from`. -/
theorem find_from_effect (copy : core.marker.Copy T) (inst : table.Test K T)
    (s : slots.Slots T N) (test : K) (p : T → Bool)
    (htest : ∀ x ∈ s.rows.val, inst.test test x = ok (p x)) (from_ r : Usize) :
    slots.Slots.find_from copy inst s test from_ = ok r ↔ r.val = findFrom s p from_.val :=
  usize_ok_iff (loop_spec inst s test p htest from_) r

theorem findFrom_le (s : slots.Slots T N) (p : T → Bool) (from_ : Nat) :
    findFrom s p from_ ≤ s.count.val := by
  unfold findFrom
  split
  · have := List.findIdx_le_length (p := picks s p) (xs := List.range' from_ (s.count.val - from_))
    simp at this; omega
  · exact le_refl _

theorem le_findFrom (s : slots.Slots T N) (p : T → Bool) (from_ : Nat) (h : from_ ≤ s.count.val) :
    from_ ≤ findFrom s p from_ := by
  unfold findFrom; simp only [h, ↓reduceIte]; omega

/-- A position the search answers below the count is picked. -/
theorem picks_findFrom (s : slots.Slots T N) (p : T → Bool) (from_ : Nat)
    (h : findFrom s p from_ < s.count.val) : picks s p (findFrom s p from_) = true := by
  unfold findFrom at h ⊢
  split at h
  · rename_i hf
    simp only [hf, ↓reduceIte] at h ⊢
    have hl : (List.range' from_ (s.count.val - from_)).findIdx (picks s p) <
        (List.range' from_ (s.count.val - from_)).length := by simp; omega
    have := List.findIdx_getElem (w := hl)
    simpa [List.getElem_range'] using this
  · omega

/-- No position from `from` before the answer is picked. -/
theorem not_picks_before (s : slots.Slots T N) (p : T → Bool) (from_ j : Nat)
    (h1 : from_ ≤ j) (h2 : j < findFrom s p from_) : picks s p j = false := by
  unfold findFrom at h2
  split at h2
  · have hi : j - from_ < (List.range' from_ (s.count.val - from_)).findIdx (picks s p) := by
      omega
    have := List.not_of_lt_findIdx hi
    simpa [List.getElem_range', show from_ + (j - from_) = j by omega] using this
  · omega

end DnsEffect.Slots
