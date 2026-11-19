module

public import QpackProtoSpec
public import Admission

@[expose] public section

/-!
The QPACK dynamic table, RFC 9204 sections 3.2.1 to 3.2.6.

There is one table model. `Http3Engine.Table` is the definition: entries
oldest first, each storing its absolute index, evicted from the front.
`Qpack.DynTable` is its positional view, the form of RFC 9204 Figures 2 to 4:
entries newest first, the absolute index of each derived from the insert
count and its position. The view's operations are the engine table's
operations seen through `Http3Engine.Refinement.tableView`, and its lookups
read the engine table that `Http3Engine.Refinement.tableOf` reconstructs.
Both orders evict with core's `Admission.trimOldest` and
`Admission.keepNewest`, and both sizes are `Admission.charge`.

On reachable tables the two forms are in bijection (RFC 9204 section 3.2.4:
live entries are consecutive and the newest has absolute index Insert Count
minus one); `Http3QpackEquivalence` proves it, and proves that every
definition here equals the one it replaced.

QPACK's own rules stay outside the table: an entry larger than the capacity
is an encoder-stream error and is never inserted (section 3.2.2), and an
entry may be evicted only once acknowledged and unreferenced (section 2.1.1).
-/

namespace Http3Engine

/- RFC 9114 section 4.2: field lines, from the QPACK specification. -/
abbrev FieldLine := Qpack.FieldLine

/-- RFC 9204 section 3.2: dynamic entries have absolute insertion identities. -/
structure Entry where
  absolute : Nat
  field : FieldLine
  deriving DecidableEq, Repr

/-- RFC 9204 section 3.2.1: table accounting includes 32 bytes per entry,
QPACK's entry size of the entry's name and value. -/
def Entry.size (e : Entry) : Nat := Qpack.Entry.size ⟨e.field.«name», e.field.value⟩

/-- RFC 9204 sections 3.2 and 3.2.2: entries are oldest first, capacity initially zero. -/
structure Table where
  capacity : Nat := 0
  insertCount : Nat := 0
  entries : List Entry := []
  deriving DecidableEq, Repr

/-- RFC 9204 section 3.2.1: current table usage. -/
def Table.size (t : Table) : Nat := Admission.charge Entry.size t.entries

/-- RFC 9204 sections 3.2.2 and 3.2.5: remove oldest entries until they fit. -/
def fitEntries (capacity : Nat) (es : List Entry) : List Entry :=
  Admission.trimOldest Entry.size capacity es

/-- RFC 9204 section 3.2.2: capacity changes preserve the insertion count. -/
def Table.resize (t : Table) (capacity : Nat) : Table :=
  { t with capacity := capacity, entries := fitEntries capacity t.entries }

/-- RFC 9204 section 3.2.2: resolve insertion operands before FIFO eviction. -/
def Table.insert (t : Table) (f : FieldLine) : Table :=
  { t with insertCount := t.insertCount + 1, entries := fitEntries t.capacity (t.entries ++ [⟨t.insertCount, { f with neverIndex := false }⟩]) }

/-- RFC 9204 sections 3.2.4 and 3.2.5: live entries are consecutive,
oldest first. Resolve an absolute index through its offset from the current
insertion count, rejecting an index that has not been inserted. Indexed
representations never inherit a literal representation's N bit. -/
def Table.dynamicField (t : Table) (absolute : Nat) : Option FieldLine :=
  if absolute < t.insertCount then
    (t.entries.reverse[t.insertCount - 1 - absolute]?).map
      (fun entry => { entry.field with neverIndex := false })
  else none

end Http3Engine

namespace Qpack

/-- The dynamic table in positional form. `entries` is newest first.
`insertCount` is the total number of insertions ever made (Section 1.1,
"Insert Count"); the entry at list position `i` has absolute index
`insertCount - 1 - i` (Section 3.2.4). Initially the capacity is zero and the
table is empty (Section 3.2.2). This is the view of an `Http3Engine.Table`;
its operations below are the engine table's. -/
structure DynTable where
  capacity : Nat := 0
  insertCount : Nat := 0
  entries : List Entry := []
  deriving DecidableEq, Repr

end Qpack

namespace Http3Engine.Refinement

def entryView (entry : Entry) : Qpack.Entry := ⟨entry.field.name, entry.field.value⟩

def fieldView (field : FieldLine) : Qpack.Entry := ⟨field.name, field.value⟩

/-- The positional view of an engine table: the same entries newest first,
without their stored identities. -/
def tableView (table : Table) : Qpack.DynTable :=
  { capacity := table.capacity, insertCount := table.insertCount,
    entries := table.entries.reverse.map entryView }

/-- The engine table a positional view describes: oldest first, the oldest
live entry with absolute index `insertCount - entries.length` and each later
one the next index (RFC 9204 section 3.2.4), and no N bit, which belongs to a
field occurrence rather than to a table entry (section 7.1.3). -/
def tableOf (t : Qpack.DynTable) : Table :=
  { capacity := t.capacity, insertCount := t.insertCount,
    entries := List.zipWith (fun absolute (e : Qpack.Entry) => ⟨absolute, ⟨e.name, e.value, false⟩⟩)
      (List.range' (t.insertCount - t.entries.length) t.entries.length) t.entries.reverse }

end Http3Engine.Refinement

namespace Qpack

open Http3Engine.Refinement (tableView tableOf entryView fieldView)

/-- Section 3.2.1: the size of the table is the sum of the sizes of its
entries. -/
def DynTable.size (t : DynTable) : Nat := (tableOf t).size

/-- The number of entries evicted so far ("d" in Figures 2 to 4). -/
def DynTable.dropped (t : DynTable) : Nat := t.insertCount - t.entries.length

/-- The entry with absolute index `a`, if it was inserted and not evicted. -/
def DynTable.getAbs (t : DynTable) (a : Nat) : Option Entry :=
  ((tableOf t).dynamicField a).map fieldView

/-- Section 3.2.5, encoder instructions: relative index 0 is the most recently
inserted entry. -/
def DynTable.getRel (t : DynTable) (r : Nat) : Option Entry :=
  ((tableOf t).entries.reverse[r]?).map entryView

/-- Sections 3.2.2: evict entries from the end of the table (the oldest) until
the size is at most `limit`. -/
def evictUntil (limit : Nat) (es : List Entry) : List Entry := Admission.keepNewest Entry.size limit es

/-- The absolute indices that `evictUntil limit` removes from `t`: the oldest
ones, starting at `t.dropped`. -/
def DynTable.evictedFor (t : DynTable) (limit : Nat) : List Nat :=
  List.range' t.dropped (t.entries.length - (evictUntil limit t.entries).length)

/-- Section 3.2.2: before a new entry is added, entries are evicted until the
size is at most (capacity - size of new entry); then the entry is added with
the next absolute index. Callers check `e.size ≤ t.capacity` first. -/
def DynTable.insert (t : DynTable) (e : Entry) : DynTable :=
  tableView ((tableOf t).insert ⟨e.name, e.value, false⟩)

/-- Sections 3.2.2 and 4.3.1: a new capacity evicts entries until the size is
at most the new capacity. -/
def DynTable.setCapacity (t : DynTable) (c : Nat) : DynTable :=
  tableView ((tableOf t).resize c)

end Qpack

/-! ## The view of the engine table

The positional view keeps everything the engine table's operations read:
the capacity, the insert count, and each entry's name, value and size in
order. So viewing a reconstructed table gives the view back, and resizing or
inserting commutes with the view. -/

namespace Http3Engine.Refinement

theorem entryView_size (entry : Entry) : (entryView entry).size = entry.size := rfl

private theorem zipWith_view (start : Nat) (es : List Qpack.Entry) :
    (List.zipWith (fun absolute (e : Qpack.Entry) => (⟨absolute, ⟨e.name, e.value, false⟩⟩ : Entry))
      (List.range' start es.length) es).map entryView = es := by
  induction es generalizing start with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.length_cons, List.range'_succ, List.zipWith_cons_cons, List.map_cons, ih]
    rfl

/-- The reconstructed table holds the view's entries, oldest first. -/
theorem tableOf_entries_view (t : Qpack.DynTable) :
    (tableOf t).entries.map entryView = t.entries.reverse := by
  have := zipWith_view (t.insertCount - t.entries.length) t.entries.reverse
  rwa [List.length_reverse] at this

/-- Viewing the table a view describes gives the view back. -/
theorem view_tableOf (t : Qpack.DynTable) : tableView (tableOf t) = t := by
  simp only [tableView, List.map_reverse, tableOf_entries_view, List.reverse_reverse]
  rfl

/-- The size of the view's entries is the engine table's size. -/
theorem view_size (table : Table) :
    ((tableView table).entries.map Qpack.Entry.size).sum = table.size := by
  simp only [tableView, Table.size, Admission.charge, List.map_reverse, List.sum_reverse,
    List.map_map]
  rfl

/-- Opposite list orders implement the same oldest-entry eviction rule. -/
theorem view_fit (capacity : Nat) (entries : List Entry) :
    Qpack.evictUntil capacity (entries.reverse.map entryView) =
      (fitEntries capacity entries).reverse.map entryView := by
  simp only [Qpack.evictUntil, fitEntries, Admission.trimOldest, List.reverse_reverse,
    Admission.keepNewest_map]
  rfl

/-- Resizing commutes with the view. -/
theorem view_resize (table : Table) (capacity : Nat) :
    tableView (table.resize capacity) =
      { (tableView table) with
        capacity := capacity
        entries := Qpack.evictUntil capacity (tableView table).entries } := by
  simp only [Table.resize, tableView, view_fit]

/-- Inserting an entry that fits commutes with the view. -/
theorem view_insert (table : Table) (field : FieldLine)
    (fits : field.name.length + field.value.length + 32 ≤ table.capacity) :
    tableView (table.insert field) =
      { (tableView table) with
        insertCount := table.insertCount + 1
        entries := ⟨field.name, field.value⟩ :: Qpack.evictUntil
          (table.capacity - (field.name.length + field.value.length + 32)) (tableView table).entries } := by
  have fits' : Entry.size ⟨table.insertCount, { field with neverIndex := false }⟩ ≤ table.capacity :=
    fits
  simp only [Table.insert, tableView, view_fit, fitEntries]
  rw [Admission.trimOldest_append_of_le Entry.size _ fits']
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.map_cons]
  rfl

end Http3Engine.Refinement

namespace Qpack

open Http3Engine.Refinement (tableView tableOf entryView fieldView)

/-- Section 3.2.1: the size of the view is the sum of its entries' sizes. -/
theorem DynTable.size_eq_sum (t : DynTable) : t.size = (t.entries.map Entry.size).sum := by
  rw [DynTable.size, ← Http3Engine.Refinement.view_size, Http3Engine.Refinement.view_tableOf]

/-- Section 3.2.5: relative index `r` names the entry at position `r`,
newest first. -/
theorem DynTable.getRel_eq_entry (t : DynTable) (r : Nat) : t.getRel r = t.entries[r]? := by
  rw [DynTable.getRel, ← List.getElem?_map, List.map_reverse,
    Http3Engine.Refinement.tableOf_entries_view, List.reverse_reverse]

/-- Section 3.2.4: absolute index `a` names the entry at position
`insertCount - 1 - a`, newest first. -/
theorem DynTable.getAbs_eq_entry (t : DynTable) (a : Nat) :
    t.getAbs a = if a < t.insertCount then t.entries[t.insertCount - 1 - a]? else none := by
  simp only [DynTable.getAbs, Http3Engine.Table.dynamicField]
  change Option.map fieldView (if a < t.insertCount then _ else none) = _
  by_cases below : a < t.insertCount
  · simp only [below, ↓reduceIte, Option.map_map]
    have same : (fieldView ∘ fun entry : Http3Engine.Entry => { entry.field with neverIndex := false }) =
        entryView := rfl
    rw [same, ← List.getElem?_map, List.map_reverse,
      Http3Engine.Refinement.tableOf_entries_view, List.reverse_reverse]
    rfl
  · simp [below]

end Qpack
