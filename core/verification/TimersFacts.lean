import TimersSpec

/-! # Facts about the timer table spec used by the core proofs

Spec-only lemmas: they read no translation. `core/src/timers.rs` keeps its
timers last to fire first, so the spec's list is the reverse of the slots.
These lemmas say what inserting into and removing from that reversed list is
in the spec's terms.
-/

namespace TimersSpec.TimerTable

variable {K : Type} {cmp : K → K → Ordering}

/-- Timers that `e` does not fire before stay in front of it. -/
theorem orderedInsert_append_of_not_before {e : Timer K} {xs ys : List (Timer K)}
    (h : ∀ x ∈ xs, ¬ Timer.Before cmp e x) :
    orderedInsert cmp e (xs ++ ys) = xs ++ orderedInsert cmp e ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx : ¬ Timer.Before cmp e x := h x List.mem_cons_self
    have hr : ∀ y ∈ rest, ¬ Timer.Before cmp e y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.cons_append, orderedInsert, hx, ↓reduceIte, ih hr]

private theorem insertIdx_eq_take_append_drop {α : Type} {e : α} :
    ∀ {s : List α} {i : Nat}, i ≤ s.length → s.insertIdx i e = s.take i ++ e :: s.drop i
  | [], 0, _ => rfl
  | _ :: _, 0, _ => rfl
  | x :: rest, i + 1, h => by
    rw [List.insertIdx_succ_cons, insertIdx_eq_take_append_drop (s := rest) (by simpa using h)]
    rfl

variable [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]

/-- Inserting `e` at position `i` of a list kept last to fire first, where
every timer from `i` on fires before `e` and the one before `i` does not, is
`orderedInsert` on the reversed list. -/
theorem reverse_insertIdx_eq_orderedInsert_reverse {s : List (Timer K)} {e : Timer K} {i : Nat}
    (hi : i ≤ s.length) (hkey : e.key ∉ s.map (·.key))
    (hafter : ∀ x ∈ s.drop i, Timer.Before cmp x e)
    (hstop : ∀ h : 0 < i, ¬ Timer.Before cmp (s[i - 1]'(by omega)) e) :
    (s.insertIdx i e).reverse = orderedInsert cmp e s.reverse := by
  rw [insertIdx_eq_take_append_drop hi]
  have hs : s.reverse = (s.drop i).reverse ++ (s.take i).reverse := by
    conv => lhs; rw [← List.take_append_drop i s]
    rw [List.reverse_append]
  rw [hs, List.reverse_append, List.reverse_cons, List.append_assoc]
  rw [orderedInsert_append_of_not_before (fun x hx =>
    Timer.before_asymm (hafter x (List.mem_reverse.mp hx)))]
  congr 1
  cases i with
  | zero => simp [orderedInsert]
  | succ j =>
    have hj : j < s.length := by omega
    have htake : s.take (j + 1) = s.take j ++ [s[j]] := List.take_succ_eq_append_getElem hj
    rw [htake, List.reverse_append]
    simp only [List.reverse_singleton, List.singleton_append]
    have hne : e.key ≠ s[j].key := fun h =>
      hkey (List.mem_map.mpr ⟨s[j], List.getElem_mem hj, h.symm⟩)
    have hb : Timer.Before cmp e s[j] :=
      Timer.before_total (Ne.symm hne) (hstop (Nat.succ_pos j))
    simp [orderedInsert, hb]

/-- With one timer per key, removing the timers of `s[i].key` removes just
`s[i]`. -/
theorem withoutKey_eq_eraseIdx [DecidableEq K] {s : List (Timer K)} {i : Nat} (hi : i < s.length)
    (hn : (s.map (·.key)).Nodup) : withoutKey s[i].key s = s.eraseIdx i := by
  induction s generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    have hrest : (rest.map (·.key)).Nodup := (List.nodup_cons.mp (by simpa using hn)).2
    have hx : x.key ∉ rest.map (·.key) := (List.nodup_cons.mp (by simpa using hn)).1
    cases i with
    | zero =>
      have habs : ∀ y ∈ rest, y.key ≠ x.key := fun y hy h =>
        hx (List.mem_map.mpr ⟨y, hy, h⟩)
      simp only [List.getElem_cons_zero, List.eraseIdx_cons_zero]
      simp only [withoutKey, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      exact withoutKey_of_absent habs
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      have hne : x.key ≠ rest[j].key := fun h =>
        hx (List.mem_map.mpr ⟨rest[j], List.getElem_mem hj, h.symm⟩)
      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
      have := ih hj hrest
      simp only [withoutKey, List.filter_cons, ne_eq, hne, not_false_eq_true, decide_true,
        ↓reduceIte] at this ⊢
      rw [this]

end TimersSpec.TimerTable
