import FictionetEngineDns
import DnsEngine.Effect.Table.Any
import CoreProofs.Lemmas.Loop.For
import DnsEngine.Effect.Lib.Bind

/-! # `table::remove`

`table::remove` drops the live rows (`live rows count`) that pass the row
test and keeps the others in order at the front. For a test that answers `p`
on every live row, the call answers the number of kept rows (`keptCount`)
and the rows `removed rows count p`: the kept rows (`kept rows count p`)
first, then the array as it was from that position on. `remove_eq` states
it; it is the only proof that unfolds `table::remove`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib
open Loop

set_option autoImplicit false

namespace DnsEffect.Table

variable {T K : Type} {N : Usize}

/-- The live rows `remove` keeps: those the test does not pick, in order. -/
def kept (rows : Array T N) (count : Usize) (p : T → Bool) : List T :=
  (live rows count).filter (fun x => !p x)

theorem kept_length_le (rows : Array T N) (count : Usize) (p : T → Bool) :
    (kept rows count p).length ≤ N.val := by
  have h1 := List.length_filter_le (fun x => !p x) (live rows count)
  have h2 : (live rows count).length ≤ N.val := by
    unfold live; rw [List.length_take, rows.property]; omega
  unfold kept; omega

theorem kept_length_le_count (rows : Array T N) (count : Usize) (p : T → Bool) :
    (kept rows count p).length ≤ count.val := by
  have h1 := List.length_filter_le (fun x => !p x) (live rows count)
  have h2 : (live rows count).length ≤ count.val := by
    unfold live; rw [List.length_take]; omega
  unfold kept; omega

/-- The rows after `remove`: the kept rows first, then the rows as they were. -/
def removed (rows : Array T N) (count : Usize) (p : T → Bool) : Array T N :=
  Array.from (kept rows count p ++ rows.val.drop (kept rows count p).length) (by
    rw [List.length_append, List.length_drop, rows.property]
    have := kept_length_le rows count p; omega)

theorem removed_val (rows : Array T N) (count : Usize) (p : T → Bool) :
    (removed rows count p).val = kept rows count p ++ rows.val.drop (kept rows count p).length := by
  simp only [removed, Array.from_val]

/-- The kept rows among the first `a` live rows. -/
private def keptTo (rows : Array T N) (count : Usize) (p : T → Bool) (a : Nat) : List T :=
  ((live rows count).take a).filter (fun x => !p x)

private theorem keptTo_length_le (rows : Array T N) (count : Usize) (p : T → Bool) (a : Nat) :
    (keptTo rows count p a).length ≤ a := by
  have h1 := List.length_filter_le (fun x => !p x) ((live rows count).take a)
  unfold keptTo; rw [List.length_take] at h1; omega

/-- The loop's invariant: the rows hold the kept rows of the first `a` live
rows, then the original rows from that position on. -/
private theorem remove_loop_spec (inst : table.Test K T) (rows : Array T N) (count : Usize)
    (test : K) (p : T → Bool) (htest : ∀ x ∈ live rows count, inst.test test x = ok (p x))
    (cur : Array T N) (kc at_ : Usize)
    (hcur : cur.val = keptTo rows count p at_.val ++ rows.val.drop (keptTo rows count p at_.val).length)
    (hkc : kc.val = (keptTo rows count p at_.val).length) :
    ∃ c : Usize, table.remove_loop inst cur count test kc at_ = ok (c, removed rows count p) ∧
      c.val = (kept rows count p).length := by
  have hlen : rows.val.length = N.val := rows.property
  have hlive : (live rows count).length = min count.val N.val := by
    unfold live; rw [List.length_take, hlen]
  unfold table.remove_loop
  by_cases hc : at_ < count
  · have hcv : at_.val < count.val := hc
    obtain ⟨at1, hat1, hv⟩ := loopIndex_next at_ count hcv
    simp only [hc, ↓reduceIte]
    by_cases hn : at_ < N
    · have hnv : at_.val < N.val := hn
      have hi : at_.val < (live rows count).length := by rw [hlive]; omega
      have hk := keptTo_length_le rows count p at_.val
      have hget : (live rows count)[at_.val] = rows.val[at_.val]'(by omega) := by
        simp only [live, List.getElem_take]
      have hmem : rows.val[at_.val]'(by omega) ∈ live rows count := by
        rw [← hget]; exact List.getElem_mem hi
      have htake : (live rows count).take (at_.val + 1) =
          (live rows count).take at_.val ++ [rows.val[at_.val]'(by omega)] := by
        rw [← hget]; exact List.take_succ_eq_append_getElem hi
      have hcurlen : cur.val.length = N.val := cur.property
      have hread : cur.val[at_.val]'(by omega) = rows.val[at_.val]'(by omega) := by
        simp only [hcur]
        rw [List.getElem_append_right (by omega), List.getElem_drop]
        congr 1; omega
      have hidx : Array.index_usize cur at_ = ok (rows.val[at_.val]'(by omega)) := by
        rw [index_live cur at_ hnv]; exact congrArg ok hread
      simp only [hn, ↓reduceIte, hidx, bind_ok, htest _ hmem]
      cases hp : p (rows.val[at_.val]'(by omega)) with
      | true =>
        have hkeep : keptTo rows count p at1.val = keptTo rows count p at_.val := by
          unfold keptTo; rw [hv, htake, List.filter_append]; simp [hp]
        simp only [↓reduceIte, hat1, bind_ok]
        exact remove_loop_spec inst rows count test p htest cur kc at1
          (by rw [hkeep]; exact hcur) (by rw [hkeep]; exact hkc)
      | false =>
        have hkeep : keptTo rows count p at1.val =
            keptTo rows count p at_.val ++ [rows.val[at_.val]'(by omega)] := by
          unfold keptTo; rw [hv, htake, List.filter_append]; simp [hp]
        have hkcN : kc.val < N.val := by omega
        obtain ⟨cur1, hu, hcur1⟩ := ok_of_spec (Array.update_spec cur kc
          (rows.val[at_.val]'(by omega)) (by scalar_tac))
        obtain ⟨kc1, hkc1, hkv⟩ := loopIndex_next kc count (by omega)
        simp only [Bool.false_eq_true, ↓reduceIte, hu, hkc1, hat1, bind_ok]
        apply remove_loop_spec inst rows count test p htest cur1 kc1 at1
        · rw [hcur1, Array.set_val_eq, hcur, hkeep, hkc]
          rw [List.set_append_right _ _ (by omega)]
          simp only [Nat.sub_self, List.length_append, List.length_singleton, List.append_assoc]
          congr 1
          rw [List.drop_eq_getElem_cons (by rw [hlen]; omega)]
          simp only [List.set_cons_zero, List.singleton_append]
        · rw [hkv, hkc, hkeep, List.length_append, List.length_singleton]
    · have hnv : N.val ≤ at_.val := by scalar_tac
      have hkeep : keptTo rows count p at1.val = keptTo rows count p at_.val := by
        unfold keptTo; rw [List.take_of_length_le (by rw [hlive]; omega),
          List.take_of_length_le (by rw [hlive]; omega)]
      simp only [hn, ↓reduceIte, hat1, bind_ok]
      exact remove_loop_spec inst rows count test p htest cur kc at1
        (by rw [hkeep]; exact hcur) (by rw [hkeep]; exact hkc)
  · have hcv : count.val ≤ at_.val := by scalar_tac
    have hall : keptTo rows count p at_.val = kept rows count p := by
      unfold keptTo kept; rw [List.take_of_length_le (by rw [hlive]; omega)]
    simp only [hc, ↓reduceIte]
    refine ⟨kc, ?_, by rw [hkc, hall]⟩
    have hrows : cur = removed rows count p := by
      rw [Array.eq_iff, hcur, removed_val, hall]
    rw [hrows]
termination_by count.val - at_.val
decreasing_by all_goals omega

/-- The count of rows `remove` keeps. -/
def keptCount (rows : Array T N) (count : Usize) (p : T → Bool) : Usize :=
  UScalar.ofNatCore (kept rows count p).length
    (Nat.lt_of_le_of_lt (kept_length_le rows count p) N.hBounds)

theorem keptCount_val (rows : Array T N) (count : Usize) (p : T → Bool) :
    (keptCount rows count p).val = (kept rows count p).length :=
  UScalar.ofNatCore_val_eq _

/-- The effect lemma of `table::remove`: the count of kept rows, and the rows
with the kept ones first. -/
theorem remove_eq (copy : core.marker.Copy T) (inst : table.Test K T) (rows : Array T N)
    (count : Usize) (test : K) (p : T → Bool)
    (htest : ∀ x ∈ live rows count, inst.test test x = ok (p x)) :
    table.remove copy inst rows count test = ok (keptCount rows count p, removed rows count p) := by
  unfold table.remove
  obtain ⟨c, hc, hv⟩ := remove_loop_spec inst rows count test p htest rows 0#usize 0#usize
    (by simp [keptTo]) (by simp [keptTo])
  rw [hc, UScalar.eq_of_val_eq (hv.trans (keptCount_val rows count p).symm)]

end DnsEffect.Table
