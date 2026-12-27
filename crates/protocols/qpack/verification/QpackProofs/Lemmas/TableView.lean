module

public import Qpack.Facts.DecodeTable
public import HpackDecodeSpec
public import HpackProofs.Lemmas.Evict

@[expose] public section

set_option autoImplicit false

/-! # The QPACK table as the shared ring's entry list

The decoder keeps its dynamic table on the HPACK crate's ring
(`fictionet_proto_hpack::table`), whose proofs speak of `Hpack.Field` lists
newest first, `Hpack.evictTo` and `Hpack.insertEntry`. The QPACK spec's
positional table `Qpack.DynTable` is newest first too, and its capacity
change and insertion (RFC 9204 sections 3.2.2 and 4.3) evict from the end
like HPACK's (RFC 7541 sections 4.3 and 4.4), with the same entry size (name,
value, 32).
This file states that correspondence; it imports no translation. -/

namespace QpackRefines

open Qpack

/-- A QPACK entry as the ring's field. -/
def entryField (e : Entry) : Hpack.Field := ⟨e.name, e.value⟩

/-- The ring's entries for a positional table. -/
def ringOf (t : DynTable) : List Hpack.Field := t.entries.map entryField

theorem entrySize_field (e : Entry) : Hpack.entrySize (entryField e) = e.size := rfl

/-- One round of `evictUntil`: entries that fit stay; otherwise the oldest
goes and eviction goes on. -/
theorem evictUntil_step (c : Nat) (es : List Entry) :
    evictUntil c es = if (es.map Entry.size).sum ≤ c then es else evictUntil c es.dropLast := by
  unfold evictUntil
  cases h : es.reverse with
  | nil =>
    have : es = [] := List.reverse_eq_nil_iff.mp h
    subst this
    simp [evictOldest]
  | cons oldest newer =>
    have hes : es = newer.reverse ++ [oldest] := by
      rw [← List.reverse_reverse es, h]; simp
    have hdrop : es.dropLast = newer.reverse := by rw [hes]; simp
    have hsum : (es.map Entry.size).sum = ((oldest :: newer).map Entry.size).sum := by
      rw [hes]; simp [List.sum_append]; omega
    rw [hdrop, List.reverse_reverse, hsum]
    simp only [evictOldest]
    split
    · rw [← h, List.reverse_reverse]
    · rfl

theorem tableSize_ring (es : List Entry) :
    Hpack.tableSize (es.map entryField) = (es.map Entry.size).sum := by
  simp only [Hpack.tableSize, List.map_map]; rfl

theorem evictUntil_ring (c : Nat) :
    ∀ (n : Nat) (es : List Entry), es.length ≤ n →
      (evictUntil c es).map entryField = Hpack.evictTo c (es.map entryField)
  | 0, es, h => by
    have : es = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
    subst this
    simp [evictUntil, evictOldest, Hpack.evictTo, Hpack.evictLoop]
  | n + 1, es, h => by
    rw [evictUntil_step, HpackRefines.evictTo_step, tableSize_ring]
    split
    · rfl
    · rw [← List.map_dropLast]
      exact evictUntil_ring c n es.dropLast (by simp; omega)

/-- Section 3.2.2: a new capacity keeps the newest entries that fit it. -/
theorem setCapacity_eq (t : DynTable) (c : Nat) :
    t.setCapacity c = { t with capacity := c, entries := evictUntil c t.entries } := rfl

theorem setCapacity_ring (t : DynTable) (c : Nat) :
    ringOf (t.setCapacity c) = Hpack.evictTo c (ringOf t) :=
  evictUntil_ring c _ t.entries (Nat.le_refl _)

/-- Section 3.2.2: an entry is added newest, after the oldest entries are
evicted until it fits. -/
theorem insert_eq (t : DynTable) (e : Entry) :
    t.insert e = ⟨t.capacity, t.insertCount + 1, e :: evictUntil (t.capacity - e.size) t.entries⟩ :=
  rfl

theorem insert_ring (t : DynTable) (e : Entry) (fits : e.size ≤ t.capacity) :
    ringOf (t.insert e) = Hpack.insertEntry t.capacity (entryField e) (ringOf t) := by
  rw [insert_eq t e]
  simp only [ringOf, List.map_cons, Hpack.insertEntry]
  rw [ite_eq_left (show Hpack.entrySize (entryField e) ≤ t.capacity from fits),
    evictUntil_ring _ _ t.entries (Nat.le_refl _), entrySize_field]

/-- Section 3.2.1: the size of the table is the size of its ring. -/
theorem size_ring (t : DynTable) : t.size = Hpack.tableSize (ringOf t) := by
  rw [ringOf, tableSize_ring]; rfl

theorem length_ring (t : DynTable) : (ringOf t).length = t.entries.length := by
  simp [ringOf]

/-- Section 3.2.2: after a capacity change the table fits the capacity. -/
theorem size_setCapacity (t : DynTable) (c : Nat) : (t.setCapacity c).size ≤ c := by
  rw [size_ring, setCapacity_ring]
  exact Hpack.evictTo_fits c _

theorem length_setCapacity (t : DynTable) (c : Nat) :
    (t.setCapacity c).entries.length ≤ t.entries.length := by
  rw [← length_ring, ← length_ring, setCapacity_ring]
  exact (HpackRefines.evictTo_prefix c _ (ringOf t) (Nat.le_refl _)).length_le

theorem tableSize_insertEntry_le' (m : Nat) (e : Hpack.Field) (es : List Hpack.Field) :
    Hpack.tableSize (Hpack.insertEntry m e es) ≤ m := by
  unfold Hpack.insertEntry
  split
  · have := Hpack.evictTo_fits (m - Hpack.entrySize e) es
    simp only [Hpack.tableSize, List.map_cons, List.sum_cons] at this ⊢
    omega
  · simp [Hpack.tableSize]

/-- Section 3.2.2: after an insertion that fits, the table fits its capacity. -/
theorem size_insert (t : DynTable) (e : Entry) (fits : e.size ≤ t.capacity) :
    (t.insert e).size ≤ t.capacity := by
  rw [size_ring, insert_ring t e fits]
  exact tableSize_insertEntry_le' t.capacity (entryField e) (ringOf t)

theorem length_insert (t : DynTable) (e : Entry) :
    (t.insert e).entries.length ≤ t.entries.length + 1 := by
  have h := (HpackRefines.evictTo_prefix (t.capacity - e.size) _ (t.entries.map entryField)
    (Nat.le_refl _)).length_le
  rw [← evictUntil_ring _ _ t.entries (Nat.le_refl _)] at h
  simp only [List.length_map] at h
  simp only [insert_eq, List.length_cons]
  omega

end QpackRefines
