module

public import HpackDecodeSpec

@[expose] public section

/-! # Eviction (RFC 7541 Sections 4.3 and 4.4), as the spec's `evictTo`

`Hpack.evictTo max t` drops entries from the end of `t` until its size is at
most `max`. These are facts about that definition alone: one round of it, a
table that already fits, and that it keeps a prefix of the table. -/

namespace HpackRefines

/-- The rounds `evictLoop` is given do not matter once there are enough of
them for every entry. -/
theorem evictLoop_fuel (max : Nat) :
    ∀ (n m : Nat) (t : List Hpack.Field), t.length ≤ n → t.length ≤ m →
      Hpack.evictLoop max n t = Hpack.evictLoop max m t
  | 0, m, t, hn, _ => by
    have : t = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hn)
    subst this
    cases m <;> simp [Hpack.evictLoop, Hpack.tableSize]
  | n + 1, 0, t, _, hm => by
    have : t = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hm)
    subst this
    simp [Hpack.evictLoop, Hpack.tableSize]
  | n + 1, m + 1, t, hn, hm => by
    simp only [Hpack.evictLoop]
    split
    · rfl
    · exact evictLoop_fuel max n m t.dropLast (by simp; omega) (by simp; omega)

/-- One round of eviction: a table that fits stays; otherwise its oldest entry
goes and eviction goes on. -/
theorem evictTo_step (max : Nat) (t : List Hpack.Field) :
    Hpack.evictTo max t =
      if Hpack.tableSize t ≤ max then t else Hpack.evictTo max t.dropLast := by
  cases h : t.length with
  | zero =>
    have : t = [] := List.eq_nil_of_length_eq_zero h
    subst this
    simp [Hpack.evictTo, Hpack.evictLoop, Hpack.tableSize]
  | succ k =>
    unfold Hpack.evictTo
    rw [h]
    simp only [Hpack.evictLoop]
    split
    · rfl
    · exact evictLoop_fuel max k _ t.dropLast (by simp; omega) (by simp)

theorem evictTo_of_fits {max : Nat} {t : List Hpack.Field} (h : Hpack.tableSize t ≤ max) :
    Hpack.evictTo max t = t := by
  rw [evictTo_step]; simp [h]

theorem evictTo_dropLast {max : Nat} {t : List Hpack.Field} (h : max < Hpack.tableSize t) :
    Hpack.evictTo max t = Hpack.evictTo max t.dropLast := by
  rw [evictTo_step]; simp [show ¬ Hpack.tableSize t ≤ max by omega]

/-- Eviction keeps the newest entries: a prefix of the table. -/
theorem evictTo_prefix (max : Nat) :
    ∀ (n : Nat) (t : List Hpack.Field), t.length ≤ n → Hpack.evictTo max t <+: t
  | 0, t, h => by
    have : t = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
    subst this
    simp [Hpack.evictTo, Hpack.evictLoop]
  | n + 1, t, h => by
    rw [evictTo_step]
    split
    · exact List.prefix_refl t
    · exact (evictTo_prefix max n t.dropLast (by simp; omega)).trans (List.dropLast_prefix t)

end HpackRefines
