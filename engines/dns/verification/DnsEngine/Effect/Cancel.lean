import FictionetEngineDns
import Queue

/-! # DNS engine: a cancelled lookup

`Dns.cancel` (`Input::Cancel`, `engines/dns/src/lib.rs`) is how a caller
gives up a lookup. `cancel_retracts` says what it does to the translated
engine, for every engine state whose lookup list fits its table:

* every lookup with that handle leaves the lookup list, and the others stay
  in their order (`live`);
* when a live lookup had that handle, its queued queries leave the output
  queue and every other output stays, in order (an earlier lookup's result
  with the same handle is never taken); when none had it, every queued
  output of that handle (the result its ended lookup left) leaves the queue
  and the others stay in order.

No lookup is left to send for that handle and none of its queries is queued,
so nothing more is sent for it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineCancel

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {L S A C Q P X : Std.Usize}

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem bind_eq_ok {α : Type u} {β : Type v} {m : Result α} {f : α → Result β} {y : β}
    (h : Aeneas.Std.bind m f = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

private theorem usize_add_ok (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ z : Std.Usize, a + b = ok z ∧ z.val = a.val + b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

private theorem usize_sub_ok (a b : Std.Usize) (h : b.val ≤ a.val) :
    ∃ z : Std.Usize, a - b = ok z ∧ z.val = a.val - b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv.1⟩

private theorem index_ok {α : Type} {n : Std.Usize} (v : Array α n) (i : Std.Usize)
    (hi : i.val < v.val.length) : Array.index_usize v i = ok (v.val[i.val]'hi) := by
  simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hi]

private theorem update_ok {α : Type} {n : Std.Usize} (v : Array α n) (i : Std.Usize) (x : α)
    (hi : i.val < v.val.length) :
    ∃ w : Array α n, Array.update v i x = ok w ∧ w.val = v.val.set i.val x := by
  obtain ⟨w, hw, hwv⟩ := ok_of_spec (Array.update_spec v i x (by simpa using hi))
  exact ⟨w, hw, by rw [hwv]; simp [Array.set]⟩

/-! ## What a `Slots` holds -/

/-- The rows of the live slots, in list order: the lookups a `Slots` of
lookups holds. -/
def live {T : Type} {N : Std.Usize} (s : slots.Slots T N) : List T :=
  (s.order.val.take s.count.val).filterMap fun o => s.rows.val[o.val]?

/-- The row in the slot at list position `i`, when that slot exists. -/
def rowAt {T : Type} {N : Std.Usize} (s : slots.Slots T N) (i : Nat) : Option T :=
  match s.order.val[i]? with
  | some o => s.rows.val[o.val]?
  | none => none

/-- A lookup the cancel of `handle` keeps. -/
def keeps (handle : Std.U64) (p : Pending S A) : Bool :=
  !decide (p.request.handle = handle)

/-- Whether a queued output belongs to lookup `handle`: its queries and its
result. -/
def ownedBy (q : Queued) (handle : Std.U64) : Bool :=
  match q with
  | .Query h _ _ _ _ => decide (h = handle)
  | .Failed h _ => decide (h = handle)
  | .Connect _ _ => false
  | .Close _ => false

/-- Every live lookup is kept when every live position holds a kept row. -/
private theorem live_all_keep (s : slots.Slots (Pending S A) L)
    (handle : Std.U64)
    (hall : ∀ i, i < s.count.val → ∀ p, rowAt s i = some p → p.request.handle ≠ handle) :
    ∀ p ∈ live s, keeps handle p = true := by
  intro p hp
  unfold live at hp
  rw [List.mem_filterMap] at hp
  obtain ⟨o, ho, hrow⟩ := hp
  rw [List.mem_iff_getElem] at ho
  obtain ⟨i, hi, hget⟩ := ho
  have hi' := hi
  rw [List.length_take] at hi'
  have hic : i < s.count.val := by omega
  have hio : i < s.order.val.length := by omega
  have hrowAt : rowAt s i = some p := by
    unfold rowAt
    rw [List.getElem?_eq_getElem hio]
    simp only [List.getElem_take] at hget
    rw [hget]; exact hrow
  simp [keeps, hall i hic p hrowAt]

/-- A position's row, read through `order[i]?`. -/
private theorem rowAt_of_order {T : Type} {N : Std.Usize} (s s' : slots.Slots T N)
    (hrows : s'.rows = s.rows) (i : Nat) (hord : s'.order.val[i]? = s.order.val[i]?) :
    rowAt s' i = rowAt s i := by
  unfold rowAt
  rw [hord, hrows]

/-! ## `find_from` with `HandleIs` -/

/-- `find_from_loop` from `at_` gives the first position from `at_` on whose
row has `handle`, or the count: the rows it passes do not have it. -/
theorem find_from_loop_handle
    (s : slots.Slots (Pending S A) L) (handle : Std.U64)
    (hcnt : s.count.val ≤ L.val) :
    ∀ (k : Nat) (at_ : Std.Usize), at_.val + k = s.count.val → ∀ r,
      slots.Slots.find_from_loop (table.HandleIs.Insts.Fictionet_engine_dnsTableTestPending S A)
        s handle at_ = ok r →
      at_.val ≤ r.val ∧ r.val ≤ s.count.val ∧
      (∀ i, at_.val ≤ i → i < r.val → ∀ p, rowAt s i = some p → p.request.handle ≠ handle) ∧
      (r.val < s.count.val → ∃ p, rowAt s r.val = some p ∧ p.request.handle = handle) := by
  intro k
  induction k with
  | zero =>
    intro at_ hk r hr
    unfold slots.Slots.find_from_loop at hr
    have hng : ¬ (at_ < s.count) := by scalar_tac
    simp only [hng, ↓reduceIte, ok.injEq] at hr
    subst hr
    refine ⟨by omega, le_refl _, fun i h1 h2 => by omega, fun h => by omega⟩
  | succ k ih =>
    intro at_ hk r hr
    have hlt : at_ < s.count := by scalar_tac
    have hltL : at_ < L := by scalar_tac
    have hltLv : at_.val < L.val := by scalar_tac
    have hol : at_.val < s.order.val.length := by rw [s.order.property]; exact hltLv
    obtain ⟨at1, hat1, hat1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
    have hat1v' : at1.val = at_.val + 1 := by simpa using hat1v
    unfold slots.Slots.find_from_loop at hr
    simp only [hlt, hltL, ↓reduceIte, index_ok s.order at_ hol, lift, bind_ok] at hr
    set o := s.order.val[at_.val]'hol with ho
    by_cases hslt : (UScalar.cast .Usize o : Std.Usize) < L
    · have hsv : (UScalar.cast .Usize o : Std.Usize).val = o.val := by scalar_tac
      have hrl : (UScalar.cast .Usize o : Std.Usize).val < s.rows.val.length := by
        rw [s.rows.property]; scalar_tac
      have hrl' : o.val < s.rows.val.length := by rw [← hsv]; exact hrl
      have hrow : rowAt s at_.val = some (s.rows.val[o.val]'hrl') := by
        unfold rowAt
        rw [List.getElem?_eq_getElem hol, ← ho]
        exact List.getElem?_eq_getElem hrl'
      simp only [hslt, ↓reduceIte, index_ok s.rows _ hrl, bind_ok,
        table.HandleIs.Insts.Fictionet_engine_dnsTableTestPending.test] at hr
      have hrowsame : (s.rows.val[(UScalar.cast .Usize o : Std.Usize).val]'hrl) =
          s.rows.val[o.val]'hrl' := by simp only [hsv]
      rw [hrowsame] at hr
      by_cases hh : (s.rows.val[o.val]'hrl').request.handle = handle
      · simp only [hh, decide_true, ↓reduceIte, ok.injEq] at hr
        subst hr
        refine ⟨le_refl _, by omega, fun i h1 h2 => by omega, fun _ => ⟨_, hrow, hh⟩⟩
      · simp only [hh, decide_false, Bool.false_eq_true, ↓reduceIte, hat1, bind_ok] at hr
        obtain ⟨h1, h2, h3, h4⟩ := ih at1 (by omega) r hr
        refine ⟨by omega, h2, fun i hi1 hi2 p hp => ?_, h4⟩
        by_cases hia : i = at_.val
        · subst hia; rw [hrow] at hp; cases hp; exact hh
        · exact h3 i (by omega) hi2 p hp
    · simp only [hslt, ↓reduceIte, hat1, bind_ok] at hr
      obtain ⟨h1, h2, h3, h4⟩ := ih at1 (by omega) r hr
      refine ⟨by omega, h2, fun i hi1 hi2 p hp => ?_, h4⟩
      by_cases hia : i = at_.val
      · subst hia
        unfold rowAt at hp
        rw [List.getElem?_eq_getElem hol, ← ho] at hp
        have hrows : o.val < s.rows.val.length := by
          by_contra hno
          have hnone : s.rows.val[o.val]? = none := List.getElem?_eq_none (by omega)
          simp only [hnone] at hp
          cases hp
        exact absurd (by rw [s.rows.property] at hrows; scalar_tac) hslt
      · exact h3 i (by omega) hi2 p hp

/-! ## `remove_at` -/

/-- After `shift_up_loop` has visited positions `fr` to `k - 1`, each slot
number in positions `fr - 1` to `k - 2` is the one that followed it. -/
private theorem shift_up_loop_spec {N : Std.Usize} (order : Array Std.U16 N) (count : Std.Usize)
    (fr : Nat) (hfr : 1 ≤ fr) (hcount : count.val ≤ N.val) :
    ∀ (j : Nat) (k : Std.Usize) (cur : Array Std.U16 N), k.val + j = count.val → fr ≤ k.val →
      (∀ idx, cur.val[idx]? =
        if fr - 1 ≤ idx ∧ idx + 1 < k.val then order.val[idx + 1]? else order.val[idx]?) →
      ∃ out, slots.shift_up_loop cur count k = ok out ∧
        ∀ idx, out.val[idx]? =
          if fr - 1 ≤ idx ∧ idx + 1 < count.val then order.val[idx + 1]? else order.val[idx]? := by
  intro j
  induction j with
  | zero =>
    intro k cur hk _ hcur
    have hng : ¬ (k < count) := by scalar_tac
    refine ⟨cur, by unfold slots.shift_up_loop; simp [hng], fun idx => ?_⟩
    rw [hcur idx, show k.val = count.val by omega]
  | succ j ih =>
    intro k cur hk hfrk hcur
    have hlt : k < count := by scalar_tac
    have hltN : k < N := by scalar_tac
    have hpos : k > 0#usize := by scalar_tac
    have hkv : k.val < N.val := by scalar_tac
    have hcl : k.val < cur.val.length := by rw [cur.property]; exact hkv
    obtain ⟨km1, hkm1, hkm1v⟩ := usize_sub_ok k 1#usize (by scalar_tac)
    have hkm1v' : km1.val = k.val - 1 := by simpa using hkm1v
    have hupl : km1.val < cur.val.length := by rw [cur.property]; omega
    obtain ⟨cur1, hupd, hcur1⟩ := update_ok cur km1 (cur.val[k.val]'hcl) hupl
    obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok k 1#usize (by scalar_tac)
    have hk1v' : k1.val = k.val + 1 := by simpa using hk1v
    have hck : cur.val[k.val]? = order.val[k.val]? := by
      rw [hcur k.val]
      have hn : ¬ (fr - 1 ≤ k.val ∧ k.val + 1 < k.val) := by omega
      simp only [hn, ↓reduceIte]
    have hcur1' : ∀ idx, cur1.val[idx]? =
        if fr - 1 ≤ idx ∧ idx + 1 < k1.val then order.val[idx + 1]? else order.val[idx]? := by
      intro idx
      rw [hcur1, List.getElem?_set]
      by_cases hi : km1.val = idx
      · have hy : fr - 1 ≤ idx ∧ idx + 1 < k1.val := by omega
        simp only [hi, ↓reduceIte, hy, and_self]
        have hidxl : idx < cur.val.length := by rw [← hi]; exact hupl
        simp only [hidxl, ↓reduceIte]
        rw [← List.getElem?_eq_getElem hcl, hck, show idx + 1 = k.val by omega]
      · simp only [hi, ↓reduceIte]
        rw [hcur idx]
        by_cases hc : fr - 1 ≤ idx ∧ idx + 1 < k.val
        · have hc' : fr - 1 ≤ idx ∧ idx + 1 < k1.val := ⟨hc.1, by omega⟩
          simp only [hc, hc', and_self, ↓reduceIte]
        · have hc' : ¬ (fr - 1 ≤ idx ∧ idx + 1 < k1.val) := by omega
          simp only [hc, hc', ↓reduceIte]
    obtain ⟨out, hout, hspec⟩ := ih k1 cur1 (by omega) (by omega) hcur1'
    refine ⟨out, ?_, hspec⟩
    unfold slots.shift_up_loop
    simp only [hlt, hltN, hpos, ↓reduceIte, index_ok cur k hcl, bind_ok, hkm1, hupd, hk1, hout]

/-- `remove_at` of a live position keeps the rows, has one entry less, and
leaves the live slots without the one at `at_`. -/
structure RemoveAtSpec {T : Type} {N : Std.Usize} (inst : core.marker.Copy T)
    (s : slots.Slots T N) (at_ : Std.Usize) (s' : slots.Slots T N) : Prop where
  ok_eq : slots.Slots.remove_at inst s at_ = ok s'
  rows_eq : s'.rows = s.rows
  count_pred : s'.count.val = s.count.val - 1
  order_erase : s'.order.val.take s'.count.val = (s.order.val.take s.count.val).eraseIdx at_.val
  order_sub : ∀ v ∈ s'.order.val, v ∈ s.order.val

theorem remove_at_spec {T : Type} {N : Std.Usize} (inst : core.marker.Copy T)
    (s : slots.Slots T N) (at_ : Std.Usize) (hat : at_.val < s.count.val)
    (hcnt : s.count.val ≤ N.val) :
    ∃ s', RemoveAtSpec inst s at_ s' := by
  have hge : ¬ (at_ >= s.count) := by scalar_tac
  have hgt : ¬ (s.count > N) := by scalar_tac
  have hol : at_.val < s.order.val.length := by rw [s.order.property]; omega
  obtain ⟨fr, hfr, hfrv⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
  have hfrv' : fr.val = at_.val + 1 := by simpa using hfrv
  obtain ⟨sh, hsh, hshv⟩ := shift_up_loop_spec s.order s.count fr.val (by omega) hcnt
    (s.count.val - fr.val) fr s.order (by omega) (le_refl _)
    (fun idx => by
      have : ¬ (fr.val - 1 ≤ idx ∧ idx + 1 < fr.val) := by omega
      simp only [this, ↓reduceIte])
  obtain ⟨c1, hc1, hc1v⟩ := usize_sub_ok s.count 1#usize (by omega)
  have hc1v' : c1.val = s.count.val - 1 := by simpa using hc1v
  have hshl : c1.val < sh.val.length := by rw [sh.property]; omega
  obtain ⟨fin, hfin, hfinv⟩ := update_ok sh c1 (s.order.val[at_.val]'hol) hshl
  refine ⟨{ s with order := fin, count := c1 }, {
    ok_eq := ?_, rows_eq := rfl, count_pred := hc1v', order_erase := ?_, order_sub := ?_ }⟩
  · unfold slots.Slots.remove_at
    simp only [hge, hgt, ↓reduceIte, index_ok s.order at_ hol, bind_ok, hfr, slots.shift_up,
      hsh, hc1, hfin]
  · apply List.ext_getElem?
    intro idx
    simp only [List.getElem?_take, List.getElem?_eraseIdx, hfinv, List.getElem?_set]
    by_cases hidx : idx < c1.val
    · have hne : c1.val ≠ idx := by omega
      simp only [hidx, ↓reduceIte, hne, hshv idx]
      by_cases hlo : idx < at_.val
      · have hn : ¬ (fr.val - 1 ≤ idx ∧ idx + 1 < s.count.val) := by omega
        have hic : idx < s.count.val := by omega
        simp only [hn, hlo, hic, ↓reduceIte]
      · have hy : fr.val - 1 ≤ idx ∧ idx + 1 < s.count.val := by omega
        simp only [hy, and_self, hlo, ↓reduceIte]
    · have hlo : ¬ idx < at_.val := by omega
      have hn : ¬ idx + 1 < s.count.val := by omega
      simp only [hidx, hlo, hn, ↓reduceIte]
  · intro v hv
    change v ∈ fin.val at hv
    rw [hfinv] at hv
    rcases List.mem_or_eq_of_mem_set hv with hsh' | heq
    · obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hsh'
      rw [hshv idx] at hidx
      split at hidx
      · exact List.mem_of_getElem? hidx
      · exact List.mem_of_getElem? hidx
    · rw [heq]; exact List.getElem_mem hol

/-- `remove_at` of a live position: every position of the new order, the
whole array, read through the old one. -/
theorem remove_at_order {T : Type} {N : Std.Usize} (inst : core.marker.Copy T)
    (s s' : slots.Slots T N) (at_ : Std.Usize) (hat : at_.val < s.count.val)
    (hcnt : s.count.val ≤ N.val) (h : slots.Slots.remove_at inst s at_ = ok s') :
    s'.rows = s.rows ∧ s'.count.val + 1 = s.count.val ∧
    ∀ idx, s'.order.val[idx]? =
      if idx + 1 = s.count.val then s.order.val[at_.val]?
      else if at_.val ≤ idx ∧ idx + 1 < s.count.val then s.order.val[idx + 1]?
      else s.order.val[idx]? := by
  have hge : ¬ (at_ >= s.count) := by scalar_tac
  have hgt : ¬ (s.count > N) := by scalar_tac
  have hol : at_.val < s.order.val.length := by rw [s.order.property]; omega
  obtain ⟨fr, hfr, hfrv⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
  have hfrv' : fr.val = at_.val + 1 := by simpa using hfrv
  obtain ⟨sh, hsh, hshv⟩ := shift_up_loop_spec s.order s.count fr.val (by omega) hcnt
    (s.count.val - fr.val) fr s.order (by omega) (le_refl _)
    (fun idx => by
      have : ¬ (fr.val - 1 ≤ idx ∧ idx + 1 < fr.val) := by omega
      simp only [this, ↓reduceIte])
  obtain ⟨c1, hc1, hc1v⟩ := usize_sub_ok s.count 1#usize (by omega)
  have hc1v' : c1.val = s.count.val - 1 := by simpa using hc1v
  have hshl : c1.val < sh.val.length := by rw [sh.property]; omega
  obtain ⟨fin, hfin, hfinv⟩ := update_ok sh c1 (s.order.val[at_.val]'hol) hshl
  have hrem : slots.Slots.remove_at inst s at_ = ok { s with order := fin, count := c1 } := by
    unfold slots.Slots.remove_at
    simp only [hge, hgt, ↓reduceIte, index_ok s.order at_ hol, bind_ok, hfr, slots.shift_up,
      hsh, hc1, hfin]
  rw [hrem, ok.injEq] at h
  subst h
  refine ⟨rfl, by simp only; omega, fun idx => ?_⟩
  simp only [hfinv, List.getElem?_set]
  by_cases hi : c1.val = idx
  · have hidx : idx < sh.val.length := by rw [← hi]; exact hshl
    simp only [hi, ↓reduceIte, hidx, show idx + 1 = s.count.val by omega]
    exact (List.getElem?_eq_getElem hol).symm
  · simp only [hi, ↓reduceIte, show ¬ (idx + 1 = s.count.val) by omega, hshv idx]
    by_cases hc : at_.val ≤ idx ∧ idx + 1 < s.count.val
    · have hc' : fr.val - 1 ≤ idx ∧ idx + 1 < s.count.val := ⟨by omega, hc.2⟩
      simp only [hc, hc', and_self, ↓reduceIte]
    · have hc' : ¬ (fr.val - 1 ≤ idx ∧ idx + 1 < s.count.val) := by omega
      simp only [hc, hc', ↓reduceIte]

/-- Dropping, from a list, an entry whose row is not kept leaves the kept
rows as they were. -/
private theorem filter_filterMap_eraseIdx {α β : Type} (l : List α) (f : α → Option β)
    (keep : β → Bool) (i : Nat) (hi : i < l.length) (p : β) (hp : f (l[i]'hi) = some p)
    (hk : keep p = false) :
    ((l.eraseIdx i).filterMap f).filter keep = (l.filterMap f).filter keep := by
  have hsplit : l = l.take i ++ l[i]'hi :: l.drop (i + 1) := by
    have h := List.take_append_drop i l
    rw [List.drop_eq_getElem_cons hi] at h
    exact h.symm
  conv => rhs; rw [hsplit]
  rw [List.eraseIdx_eq_take_drop_succ, List.filterMap_append, List.filterMap_append,
    List.filterMap_cons, hp]
  simp [List.filter_append, List.filter_cons, hk]

/-! ## `remove_handle` and `cancel` -/

/-- The loop of `remove_handle`: from position `at_`, which holds a row with
`handle` unless it is the count, with no such row before it, it removes every
row with `handle` and keeps the others in order. -/
private theorem remove_handle_loop_spec (handle : Std.U64) :
    ∀ (n : Nat) (s : slots.Slots (Pending S A) L) (credits : Std.U64) (at_ : Std.Usize),
      s.count.val ≤ n → s.count.val ≤ L.val → at_.val ≤ s.count.val →
      (∀ i, i < at_.val → ∀ p, rowAt s i = some p → p.request.handle ≠ handle) →
      (at_.val < s.count.val → ∃ p, rowAt s at_.val = some p ∧ p.request.handle = handle) →
      ∀ res, lookup.remove_handle_loop s handle credits at_ = ok res →
        let (rows', order', count', credits') := res
        live ({ rows := rows', order := order', count := count' } :
          slots.Slots (Pending S A) L) = (live s).filter (keeps handle) ∧
        credits.val ≤ credits'.val ∧ (at_.val < s.count.val → credits.val < credits'.val) := by
  intro n
  induction n with
  | zero =>
    intro s credits at_ hn hcnt hat hpre hmatch res hres
    have hng : ¬ (at_ < s.count) := by scalar_tac
    unfold lookup.remove_handle_loop at hres
    simp only [hng, ↓reduceIte, ok.injEq] at hres
    subst hres
    have hall := live_all_keep s handle (fun i hi p hp => hpre i (by omega) p hp)
    rw [List.filter_eq_self.mpr hall]
    exact ⟨rfl, le_refl _, fun h => by omega⟩
  | succ n ih =>
    intro s credits at_ hn hcnt hat hpre hmatch res hres
    by_cases hlt : at_ < s.count
    · have hltv : at_.val < s.count.val := by scalar_tac
      obtain ⟨p, hrow, hph⟩ := hmatch hltv
      unfold lookup.remove_handle_loop at hres
      simp only [hlt, ↓reduceIte] at hres
      obtain ⟨slot, hslot, hres⟩ := bind_eq_ok hres
      obtain ⟨credits1, hcred, hres⟩ := bind_eq_ok hres
      -- The removed row's slot is a row of the table, and adds its credits.
      have hcred1 : credits.val < credits1.val := by
        have hltL : at_ < L := by scalar_tac
        have hol : at_.val < s.order.val.length := by rw [s.order.property]; scalar_tac
        unfold slots.Slots.slot at hslot
        simp only [hltL, ↓reduceIte, index_ok s.order at_ hol, bind_ok, ok.injEq] at hslot
        subst hslot
        have hrl : (s.order.val[at_.val]'hol).val < s.rows.val.length := by
          have h' : s.rows.val[(s.order.val[at_.val]'hol).val]? = some p := by
            unfold rowAt at hrow
            simpa [List.getElem?_eq_getElem hol] using hrow
          exact (List.getElem?_eq_some_iff.mp h').1
        have hsl : (UScalar.cast .Usize (s.order.val[at_.val]'hol) : Std.Usize) < L := by
          rw [s.rows.property] at hrl; scalar_tac
        simp only [hsl, ↓reduceIte] at hcred
        obtain ⟨p', -, hcred⟩ := bind_eq_ok hcred
        obtain ⟨i, -, hcred⟩ := bind_eq_ok hcred
        obtain ⟨i1, -, hcred⟩ := bind_eq_ok hcred
        obtain ⟨i2, hi2, hcred⟩ := bind_eq_ok hcred
        have hi2v : i2.val = i1.val + 1 := by
          have := UScalar.add_equiv i1 1#u64
          rw [hi2] at this; simp at this; omega
        have := UScalar.add_equiv credits i2
        rw [hcred] at this; simp at this; omega
      obtain ⟨s1, hrem, hres⟩ := bind_eq_ok hres
      obtain ⟨at1, hfind, hres⟩ := bind_eq_ok hres
      obtain ⟨s1', _hrm⟩ := remove_at_spec (Pending.Insts.CoreMarkerCopy S A) s at_ hltv hcnt
      have hrem' := _hrm.ok_eq; have hrows := _hrm.rows_eq; have hcount := _hrm.count_pred; have htake := _hrm.order_erase
      rw [hrem', ok.injEq] at hrem
      subst hrem
      have hc1 : s1'.count.val ≤ L.val := by omega
      obtain ⟨hr1, hr2, hr3, hr4⟩ := find_from_loop_handle s1' handle hc1
        (s1'.count.val - at_.val) at_ (by omega) at1 hfind
      -- The rows before `at_` are where they were.
      have hsame : ∀ i, i < at_.val → rowAt s1' i = rowAt s i := by
        intro i hi
        apply rowAt_of_order s s1' hrows i
        have h := congrArg (fun l => l[i]?) htake
        simp only [List.getElem?_take, List.getElem?_eraseIdx] at h
        have hi1 : i < s1'.count.val := by omega
        have hi2 : i < s.count.val := by omega
        simpa [hi, hi1, hi2] using h
      have hpre1 : ∀ i, i < at1.val → ∀ q, rowAt s1' i = some q → q.request.handle ≠ handle := by
        intro i hi q hq
        by_cases hia : i < at_.val
        · rw [hsame i hia] at hq; exact hpre i hia q hq
        · exact hr3 i (by omega) hi q hq
      obtain ⟨hih, hle, -⟩ := ih s1' credits1 at1 (by omega) hc1 hr2 hpre1 hr4 res hres
      refine ⟨?_, by omega, fun _ => by omega⟩
      rw [hih]
      -- Removing the row with `handle` at `at_` leaves the kept rows.
      unfold live
      rw [htake, hrows]
      have hal : at_.val < (s.order.val.take s.count.val).length := by
        rw [List.length_take, s.order.property]; omega
      apply filter_filterMap_eraseIdx _ _ _ at_.val hal p
      · have hol : at_.val < s.order.val.length := by rw [s.order.property]; omega
        unfold rowAt at hrow
        rw [List.getElem?_eq_getElem hol] at hrow
        simpa [List.getElem_take] using hrow
      · simp [keeps, hph]
    · unfold lookup.remove_handle_loop at hres
      simp only [hlt, ↓reduceIte, ok.injEq] at hres
      subst hres
      have hall := live_all_keep s handle (fun i hi p hp => hpre i (by scalar_tac) p hp)
      rw [List.filter_eq_self.mpr hall]
      exact ⟨rfl, le_refl _, fun h => by scalar_tac⟩

/-- `drop_where_loop` visits the unvisited items `xs` in order and keeps,
after the items it kept, those `pred` does not pick. -/
theorem drop_where_loop_spec {T K : Type} {N : Std.Usize}
    (TestInst : table.Test K T) (test : K) (pred : T → Bool)
    (htest : ∀ x, TestInst.test test x = ok (pred x)) :
    ∀ (k : Nat) (left : Std.Usize) (q : fictionet_core.queue.Queue T N) (xs kept : List T),
      left.val = k → k = xs.length → QueueProofs.Holds q (xs ++ kept) →
      ∃ q', table.drop_where_loop TestInst q test left = ok q' ∧
        QueueProofs.Holds q' (kept ++ xs.filter fun x => !pred x) := by
  intro k
  induction k with
  | zero =>
    intro left q xs kept hlv hk hh
    have hng : ¬ (left > 0#usize) := by scalar_tac
    cases xs with
    | nil => exact ⟨q, by unfold table.drop_where_loop; simp [hng], by simpa using hh⟩
    | cons _ _ => simp at hk
  | succ k ih =>
    intro left q xs kept hlv hk hh
    cases xs with
    | nil => simp at hk
    | cons x rest =>
      have hpos : left > 0#usize := by scalar_tac
      obtain ⟨q1, hpop, hh1⟩ := QueueProofs.pop_spec q (x :: rest ++ kept) hh
      simp only [List.cons_append, List.head?_cons, List.tail_cons] at hpop hh1
      obtain ⟨left1, hleft1, hleft1v⟩ := usize_sub_ok left 1#usize (by scalar_tac)
      have hl1 : left1.val = k := by simp at hleft1v; omega
      cases hp : pred x with
      | true =>
        obtain ⟨q', hloop, hh'⟩ := ih left1 q1 rest kept hl1 (by simp at hk; omega) hh1
        refine ⟨q', ?_, by simpa [List.filter_cons, hp] using hh'⟩
        unfold table.drop_where_loop
        simp only [hpos, ↓reduceIte, hpop, bind_ok]
        simp [htest x, hp, hleft1, hloop]
      | false =>
        obtain ⟨r, q2, hpush, hcase⟩ := QueueProofs.push_spec q1 (rest ++ kept) hh1 x
        have hh2 : QueueProofs.Holds q2 (rest ++ (kept ++ [x])) := by
          rcases hcase with ⟨_, _, h⟩ | ⟨hfull, _, _⟩
          · simpa [List.append_assoc] using h
          · have hcap := hh.2.1; simp at hcap hfull; omega
        obtain ⟨q', hloop, hh'⟩ := ih left1 q2 rest (kept ++ [x]) hl1 (by simp at hk; omega) hh2
        refine ⟨q', ?_, by simpa [List.filter_cons, hp, List.append_assoc] using hh'⟩
        unfold table.drop_where_loop
        simp only [hpos, ↓reduceIte, hpop, bind_ok]
        simp [htest x, hp, hpush, hleft1, hloop]

/-- Whether a queued output is a query of lookup `handle`. -/
def queryOf (q : Queued) (handle : Std.U64) : Bool :=
  match q with
  | .Query h _ _ _ _ => decide (h = handle)
  | .Failed _ _ => false
  | .Connect _ _ => false
  | .Close _ => false

/-- `drop_where`: the queue without the outputs `pred` picks, the others in
order. -/
theorem drop_where_spec {T K : Type} {N : Std.Usize} (TestInst : table.Test K T) (test : K)
    (pred : T → Bool) (htest : ∀ x, TestInst.test test x = ok (pred x))
    (q : fictionet_core.queue.Queue T N) (xs : List T) (hq : QueueProofs.Holds q xs) :
    ∃ q', table.drop_where TestInst q test = ok q' ∧
      QueueProofs.Holds q' (xs.filter fun x => !pred x) := by
  obtain ⟨q', hq', hh'⟩ := drop_where_loop_spec TestInst test pred htest
    xs.length q.len q xs [] hq.1 rfl (by simpa using hq)
  refine ⟨q', ?_, by simpa using hh'⟩
  simpa [table.drop_where, fictionet_core.queue.Queue.impl.len] using hq'

theorem queryOf_test (handle : Std.U64) (x : Queued) :
    table.Test.test table.QueryOf.Insts.Fictionet_engine_dnsTableTestQueued handle x =
      ok (queryOf x handle) := by
  unfold table.QueryOf.Insts.Fictionet_engine_dnsTableTestQueued
    table.QueryOf.Insts.Fictionet_engine_dnsTableTestQueued.test queryOf
  cases x <;> rfl

/-- A position of the list below the count holds a live row. -/
private theorem rowAt_live {T : Type} {N : Std.Usize} (s : slots.Slots T N) (i : Nat)
    (hi : i < s.count.val) (p : T) (h : rowAt s i = some p) : p ∈ live s := by
  unfold live
  rw [List.mem_filterMap]
  unfold rowAt at h
  cases ho : s.order.val[i]? with
  | none => rw [ho] at h; cases h
  | some o =>
    rw [ho] at h
    refine ⟨o, ?_, h⟩
    rw [List.mem_iff_getElem?]
    exact ⟨i, by rw [List.getElem?_take]; simp [hi, ho]⟩

/-- `Input::Cancel` (`Dns.cancel`): every lookup with `handle` leaves the
lookup list and the other lookups keep their order. When a live lookup had
`handle`, its queued queries leave the output queue and every other output
(an earlier lookup's result with the same handle too) stays, in order; when
none had it, every queued output of `handle` (the result its ended lookup
left) leaves the queue and the others stay in order. So no lookup is left to
send for `handle` and none of its queries is still queued, and a live
lookup's cancel never takes an earlier lookup's result. -/
theorem cancel_retracts
    (self self' : Dns L S A C Q P X) (handle : Std.U64) (outXs : List Queued)
    (hOut : QueueProofs.Holds self.output outXs)
    (hlcnt : self.lookups.count.val ≤ L.val)
    (hcancel : Dns.cancel self handle = ok self') :
    live self'.lookups = (live self.lookups).filter (keeps handle) ∧
    ((∃ p ∈ live self.lookups, p.request.handle = handle) →
      QueueProofs.Holds self'.output (outXs.filter fun q => !queryOf q handle)) ∧
    ((∀ p ∈ live self.lookups, p.request.handle ≠ handle) →
      QueueProofs.Holds self'.output (outXs.filter fun q => !ownedBy q handle)) := by
  unfold Dns.cancel lookup.remove_handle at hcancel
  obtain ⟨⟨credits, s⟩, hrh, hcancel⟩ := bind_eq_ok hcancel
  obtain ⟨at0, hfind, hloop⟩ := bind_eq_ok hrh
  obtain ⟨res, hres, hmk⟩ := bind_eq_ok hloop
  obtain ⟨_, hr2, hr3, hr4⟩ := find_from_loop_handle self.lookups handle hlcnt
    self.lookups.count.val 0#usize (by simp) at0 hfind
  obtain ⟨hlive, -, hpos⟩ := remove_handle_loop_spec handle self.lookups.count.val self.lookups
    0#u64 at0 (le_refl _) hlcnt hr2 (fun i hi p hp => hr3 i (by simp) hi p hp) hr4 res hres
  obtain ⟨rows, order, count, cr⟩ := res
  have hmk' : (ok (cr, ({ rows := rows, order := order, count := count } :
      slots.Slots (Pending S A) L)) : Result _) = ok (credits, s) := hmk
  simp only [ok.injEq, Prod.mk.injEq] at hmk'
  obtain ⟨hcr, hs⟩ := hmk'
  subst hs
  subst hcr
  -- A live lookup had `handle` exactly when the credits are positive.
  have hiff : (∃ p ∈ live self.lookups, p.request.handle = handle) ↔ cr > 0#u64 := by
    constructor
    · rintro ⟨p, hp, hph⟩
      by_cases hat : at0.val < self.lookups.count.val
      · have := hpos hat; simp at this; scalar_tac
      · have hall := live_all_keep self.lookups handle
          (fun i hi q hq => hr3 i (by simp) (by omega) q hq)
        have := hall p hp
        simp [keeps, hph] at this
    · intro hc
      by_cases hat : at0.val < self.lookups.count.val
      · obtain ⟨p, hrow, hph⟩ := hr4 hat
        exact ⟨p, rowAt_live _ _ hat p hrow, hph⟩
      · have hle : at0.val = self.lookups.count.val := by omega
        exfalso
        unfold lookup.remove_handle_loop at hres
        have hng : ¬ (at0 < self.lookups.count) := by scalar_tac
        simp only [hng, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hres
        obtain ⟨-, -, -, h0⟩ := hres
        rw [← h0] at hc
        simp at hc
  have hdrops : ∀ {K : Type} (inst : table.Test K Queued) (test : K) (pred : Queued → Bool),
      (∀ x, inst.test test x = ok (pred x)) → ∀ q,
      table.drop_where inst self.output test = ok q →
      QueueProofs.Holds q (outXs.filter fun x => !pred x) := by
    intro K inst test pred htest q hdrop
    have hdrop' : table.drop_where_loop inst self.output test self.output.len = ok q := by
      simpa [table.drop_where, fictionet_core.queue.Queue.impl.len] using hdrop
    obtain ⟨q', hq', hh'⟩ := drop_where_loop_spec inst test pred htest
      outXs.length self.output.len self.output outXs [] hOut.1 rfl (by simpa using hOut)
    rw [hq', ok.injEq] at hdrop'
    subst hdrop'
    simpa using hh'
  by_cases hc : cr > 0#u64
  · simp only [Aeneas.Std.uncurry_apply_pair, hc, ↓reduceIte] at hcancel
    obtain ⟨cc, -, hcancel⟩ := bind_eq_ok hcancel
    obtain ⟨q, hdrop, hcancel⟩ := bind_eq_ok hcancel
    rw [ok.injEq] at hcancel
    subst hcancel
    refine ⟨hlive, fun _ => hdrops _ handle (fun x => queryOf x handle) (fun x => by
      unfold table.QueryOf.Insts.Fictionet_engine_dnsTableTestQueued
        table.QueryOf.Insts.Fictionet_engine_dnsTableTestQueued.test queryOf
      cases x <;> rfl) q hdrop, fun hnone => ?_⟩
    obtain ⟨p, hp, hph⟩ := hiff.mpr hc
    exact absurd hph (hnone p hp)
  · simp only [Aeneas.Std.uncurry_apply_pair, hc, ↓reduceIte] at hcancel
    obtain ⟨q, hdrop, hcancel⟩ := bind_eq_ok hcancel
    rw [ok.injEq] at hcancel
    subst hcancel
    refine ⟨hlive, fun h => absurd (hiff.mp h) hc, fun _ => hdrops _ handle
      (fun x => ownedBy x handle) (fun x => by
      unfold table.OwnedBy.Insts.Fictionet_engine_dnsTableTestQueued
        table.OwnedBy.Insts.Fictionet_engine_dnsTableTestQueued.test ownedBy
      cases x <;> rfl) q hdrop⟩

end DnsEngineCancel
