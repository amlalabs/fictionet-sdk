module

public import QpackDecodeSpec.Table
public import HpackDecodeSpec

@[expose] public section

set_option autoImplicit false

/-! # The QPACK table as the shared ring's entry list

The decoder keeps its dynamic table on the HPACK crate's ring
(`fictionet_proto_hpack::table`), whose proofs speak of `Hpack.Field` lists
newest first, `Hpack.evictTo` and `Hpack.insertEntry`. The QPACK spec's
positional table `Qpack.DynTable` is newest first too, and its capacity
change and insertion (RFC 9204 sections 3.2.2 and 4.3) are the same weighted
FIFO (`Admission.keepNewest`) with the same entry size (name, value, 32).
This file states that correspondence; it imports no translation. -/

namespace QpackRefines

open Qpack

/-- A QPACK entry as the ring's field. -/
def entryField (e : Entry) : Hpack.Field := ⟨e.name, e.value⟩

/-- The ring's entries for a positional table. -/
def ringOf (t : DynTable) : List Hpack.Field := t.entries.map entryField

theorem entrySize_field (e : Entry) : Hpack.entrySize (entryField e) = e.size := rfl

theorem evictUntil_ring (c : Nat) (es : List Entry) :
    (evictUntil c es).map entryField = Hpack.evictTo c (es.map entryField) := by
  rw [Hpack.evictTo_eq_keepNewest, Admission.keepNewest_map]
  rfl

/-- Section 3.2.2: a new capacity keeps the newest entries that fit it. -/
theorem setCapacity_eq (t : DynTable) (c : Nat) :
    t.setCapacity c = { t with capacity := c, entries := evictUntil c t.entries } := by
  rw [DynTable.setCapacity, Http3Engine.Refinement.view_resize,
    Http3Engine.Refinement.view_tableOf]

theorem setCapacity_ring (t : DynTable) (c : Nat) :
    ringOf (t.setCapacity c) = Hpack.evictTo c (ringOf t) := by
  rw [setCapacity_eq]
  exact evictUntil_ring c t.entries

/-- Section 3.2.2: an entry that fits the capacity is added newest, after the
oldest entries are evicted until it fits. -/
theorem insert_eq (t : DynTable) (e : Entry) (fits : e.size ≤ t.capacity) :
    t.insert e = ⟨t.capacity, t.insertCount + 1, e :: evictUntil (t.capacity - e.size) t.entries⟩ := by
  have fits' : (⟨e.name, e.value, false⟩ : FieldLine).name.length +
      (⟨e.name, e.value, false⟩ : FieldLine).value.length + 32 ≤ (Http3Engine.Refinement.tableOf t).capacity := fits
  rw [DynTable.insert, Http3Engine.Refinement.view_insert _ _ fits',
    Http3Engine.Refinement.view_tableOf]
  rfl

theorem insert_ring (t : DynTable) (e : Entry) (fits : e.size ≤ t.capacity) :
    ringOf (t.insert e) = Hpack.insertEntry t.capacity (entryField e) (ringOf t) := by
  rw [insert_eq t e fits]
  simp only [ringOf, List.map_cons, Hpack.insertEntry]
  rw [ite_eq_left (show Hpack.entrySize (entryField e) ≤ t.capacity from fits), evictUntil_ring]
  rfl

/-- Section 3.2.1: the size of the table is the size of its ring. -/
theorem size_ring (t : DynTable) : t.size = Hpack.tableSize (ringOf t) := by
  rw [DynTable.size_eq_sum]
  simp only [Hpack.tableSize, Admission.charge, ringOf, List.map_map]
  rfl

theorem length_ring (t : DynTable) : (ringOf t).length = t.entries.length := by
  simp [ringOf]


theorem size_entries (es : List Entry) (t : DynTable) (h : t.entries = es) :
    t.size = Admission.charge Entry.size es := by
  rw [DynTable.size_eq_sum, h]; rfl

/-- Section 3.2.2: after a capacity change the table fits the capacity. -/
theorem size_setCapacity (t : DynTable) (c : Nat) : (t.setCapacity c).size ≤ c := by
  rw [size_entries _ _ (by rw [setCapacity_eq])]
  exact Admission.charge_keepNewest_le _ _ _

theorem length_setCapacity (t : DynTable) (c : Nat) :
    (t.setCapacity c).entries.length ≤ t.entries.length := by
  rw [setCapacity_eq]
  exact (Admission.keepNewest_prefix _ _ _).length_le

/-- Section 3.2.2: after an insertion that fits, the table fits its capacity. -/
theorem size_insert (t : DynTable) (e : Entry) (fits : e.size ≤ t.capacity) :
    (t.insert e).size ≤ t.capacity := by
  rw [size_entries _ _ (by rw [insert_eq t e fits])]
  have := Admission.charge_keepNewest_le Entry.size (t.capacity - e.size) t.entries
  simp only [evictUntil, Admission.charge] at this ⊢
  simp only [List.map_cons, List.sum_cons]
  have hs := fits
  omega

theorem length_insert (t : DynTable) (e : Entry) (fits : e.size ≤ t.capacity) :
    (t.insert e).entries.length ≤ t.entries.length + 1 := by
  rw [insert_eq t e fits]
  have := (Admission.keepNewest_prefix Entry.size (t.capacity - e.size) t.entries).length_le
  simp only [List.length_cons, evictUntil]
  omega

end QpackRefines
