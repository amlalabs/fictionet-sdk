module

public import TimersSpec

@[expose] public section

/-! # Facts about the timer table spec used by the core proofs

Spec-only lemmas: they read no translation. The core table is a binary heap,
so the proofs meet the spec through deadlines and counts: these lemmas give
the count after `arm` and `cancel`, and say that a timer no other timer fires
before is the first in the list.
-/

namespace TimersSpec.TimerTable

variable {K : Type} {cmp : K → K → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
variable [DecidableEq K]

set_option linter.unusedSectionVars false

/-- Arming adds one timer for a key that had none and keeps the count for a
key that had one. -/
theorem len_arm {t : TimerTable K} (hv : t.Valid cmp) {k : K} {d : Nat}
    (h : (arm cmp t k d).2 = .armed) :
    len (arm cmp t k d).1 = if (deadline t k).isSome then len t else len t + 1 := by
  have he : (arm cmp t k d).1.timers = orderedInsert cmp ⟨k, d⟩ (withoutKey k t.timers) := by
    unfold arm at h ⊢
    split
    · rfl
    · rename_i hc; simp [hc] at h
  unfold len
  rw [he, (orderedInsert_perm _ _).length_eq, List.length_cons]
  cases hk : deadline t k with
  | some x =>
    simp only [Option.isSome_some, ↓reduceIte]
    exact length_withoutKey ((deadline_eq_some_iff hv k x).mp hk) hv.2.1
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [withoutKey_of_absent]
    intro e he hek
    have := (mem_iff_deadline hv e).mp he
    rw [hek, hk] at this
    cases this

/-- Arming keeps the capacity. -/
theorem capacity_arm (t : TimerTable K) (k : K) (d : Nat) :
    (arm cmp t k d).1.capacity = t.capacity := by
  unfold arm; split <;> rfl

/-- Cancelling removes one timer for a key that had one. -/
theorem len_cancel {t : TimerTable K} (hv : t.Valid cmp) (k : K) :
    len (cancel t k) = if (deadline t k).isSome then len t - 1 else len t := by
  unfold len cancel
  cases hk : deadline t k with
  | some x =>
    simp only [Option.isSome_some, ↓reduceIte]
    have := length_withoutKey ((deadline_eq_some_iff hv k x).mp hk) hv.2.1
    omega
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [withoutKey_of_absent]
    intro e he hek
    have := (mem_iff_deadline hv e).mp he
    rw [hek, hk] at this
    cases this

/-- A timer of the table that no timer of the table fires before is the
first one. -/
theorem timers_eq_cons_of_first {t : TimerTable K} (hv : t.Valid cmp) {e : Timer K}
    (he : e ∈ t.timers) (hfirst : ∀ x ∈ t.timers, ¬ Timer.Before cmp x e) :
    t.timers = e :: t.timers.tail := by
  cases hl : t.timers with
  | nil => rw [hl] at he; cases he
  | cons x rest =>
    have hp := hv.1
    rw [hl] at hp he
    rcases List.mem_cons.mp he with h | h
    · rw [h]; rfl
    · exact absurd ((List.pairwise_cons.mp hp).1 e h)
        (hfirst x (by rw [hl]; exact List.mem_cons_self))

/-- Dropping the first timer is cancelling its key. -/
theorem cancel_eq_of_cons {t : TimerTable K} (hv : t.Valid cmp) {e : Timer K}
    {rest : List (Timer K)} (hl : t.timers = e :: rest) :
    cancel t e.key = { t with timers := rest } := by
  have hn := hv.2.1
  rw [hl] at hn
  have habs : ∀ x ∈ rest, x.key ≠ e.key := by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    intro x hx hk
    exact hn.1 ⟨x, hx, hk⟩
  unfold cancel
  rw [hl]
  have : withoutKey e.key (e :: rest) = withoutKey e.key rest := by
    simp [withoutKey]
  rw [this, withoutKey_of_absent habs]

end TimersSpec.TimerTable
