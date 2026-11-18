import Http3EngineSpec
import Http3EngineSpec.EncoderTableOrder

/-!
# The QPACK table definitions the shared table replaced

HTTP/3 had two models of the QPACK dynamic table (RFC 9204 section 3.2):
the engine's `Http3Engine.Table`, oldest first with a stored absolute index
on each entry, and the protocol state's `Qpack.DynTable`, newest first with
absolute indices derived from positions. `Http3EngineSpec.QpackTable` now
has one: the engine table is the definition, and `Qpack.DynTable` is its
positional view, whose operations are the engine table's seen through
`Http3Engine.Refinement.tableView`. Eviction in both orders is core's
`Admission.trimOldest` and `Admission.keepNewest`, and table sizes are
`Admission.charge`. The evictability rule both states had is now
`Http3Engine.evictableWith`.

The definitions as they were are kept here, unchanged, under
`Http3Engine.QpackBefore` and `Qpack.QpackBefore`, with a proof that each
equals its replacement. Every one is equal on all inputs except the view's
`insert`, which is equal on its documented domain: "Callers check
`e.size ≤ t.capacity` first" (RFC 9204 section 3.2.2: a larger entry is an
encoder-stream error and is never inserted). The instruction semantics built
on it, `Qpack.applyEncoderInstr`, is equal on all inputs.

The last part proves the representation bijection: on reachable engine
tables (consecutive identities ending at Insert Count minus one, RFC 9204
section 3.2.4, and no stored N bit, section 7.1.3), `tableView` and
`tableOf` are inverse, and every table the encoder instructions produce from
the empty table is reachable.

Nothing else imports this file.
-/

namespace Http3Engine.QpackBefore

/-- `Entry.size` as it was. -/
def Entry.size (e : Entry) : Nat := e.field.«name».length + e.field.value.length + 32

/-- `Table.size` as it was. -/
def Table.size (t : Table) : Nat := (t.entries.map Entry.size).sum

/-- `fitEntries` as it was. -/
def fitEntries (capacity : Nat) (es : List Http3Engine.Entry) : List Http3Engine.Entry :=
  match es with
  | [] => []
  | _ :: rest => if (es.map Entry.size).sum ≤ capacity then es else fitEntries capacity rest

/-- `Table.resize` as it was. -/
def Table.resize (t : Http3Engine.Table) (capacity : Nat) : Http3Engine.Table :=
  { t with capacity := capacity, entries := fitEntries capacity t.entries }

/-- `Table.insert` as it was. -/
def Table.insert (t : Http3Engine.Table) (f : FieldLine) : Http3Engine.Table :=
  { t with insertCount := t.insertCount + 1, entries := fitEntries t.capacity (t.entries ++ [⟨t.insertCount, { f with neverIndex := false }⟩]) }

/-- `Evictable` as it was. -/
def Evictable (q : QpackState) (a : Nat) : Prop :=
  a < q.knownReceived ∧ ∀ o ∈ q.outstanding, o.cancelled = false → a ∉ o.references

end Http3Engine.QpackBefore

namespace Qpack.QpackBefore

/-- `DynTable.size` as it was. -/
def DynTable.size (t : DynTable) : Nat := (t.entries.map Entry.size).sum

/-- `DynTable.getAbs` as it was. -/
def DynTable.getAbs (t : DynTable) (a : Nat) : Option Entry :=
  if a < t.insertCount then t.entries[t.insertCount - 1 - a]? else none

/-- `DynTable.getRel` as it was. -/
def DynTable.getRel (t : DynTable) (r : Nat) : Option Entry := t.entries[r]?

/-- `evictUntil` as it was. -/
def evictUntil (limit : Nat) (es : List Entry) : List Entry := go es.length es
where
  go : Nat → List Entry → List Entry
    | 0, es => es
    | f + 1, es => if (es.map Entry.size).sum ≤ limit then es else go f es.dropLast

/-- `DynTable.evictedFor` as it was. -/
def DynTable.evictedFor (t : DynTable) (limit : Nat) : List Nat :=
  List.range' t.dropped (t.entries.length - (evictUntil limit t.entries).length)

/-- `DynTable.insert` as it was. -/
def DynTable.insert (t : DynTable) (e : Entry) : DynTable :=
  { t with
    entries := e :: evictUntil (t.capacity - e.size) t.entries
    insertCount := t.insertCount + 1 }

/-- `DynTable.setCapacity` as it was. -/
def DynTable.setCapacity (t : DynTable) (c : Nat) : DynTable :=
  { t with capacity := c, entries := evictUntil c t.entries }

/-- `insertedEntry` with the lookups it had. -/
def insertedEntry (t : DynTable) : EncoderInstr → Option Entry
  | .setCapacity _ => none
  | .insertNameRef (.static i) v => (staticEntry i).map fun e => ⟨e.name, v⟩
  | .insertNameRef (.dynamic r) v => (DynTable.getRel t r).map fun e => ⟨e.name, v⟩
  | .insertLiteral n v => some ⟨n, v⟩
  | .duplicate r => DynTable.getRel t r

/-- `applyEncoderInstr` with the table operations it had. -/
def applyEncoderInstr (maxCapacity : Nat) (t : DynTable) (i : EncoderInstr) : Option DynTable :=
  if maxCapacity = 0 then none else
  match i with
  | .setCapacity c => if c ≤ maxCapacity then some (DynTable.setCapacity t c) else none
  | _ =>
    match insertedEntry t i with
    | none => none
    | some e => if e.size ≤ t.capacity then some (DynTable.insert t e) else none

/-- `EncoderState.evictable` as it was. -/
def EncoderState.evictable (st : EncoderState) (a : Nat) : Prop :=
  a < st.knownReceived ∧ ∀ o ∈ st.outstanding, o.cancelled = false → a ∉ o.references

end Qpack.QpackBefore

/-! ## The engine table's definitions are unchanged -/

namespace Http3Engine.QpackEquivalence

theorem entry_size_eq (e : Entry) : QpackBefore.Entry.size e = e.size := rfl

theorem table_size_eq (t : Table) : QpackBefore.Table.size t = t.size := rfl

theorem fitEntries_eq (capacity : Nat) (es : List Entry) :
    QpackBefore.fitEntries capacity es = fitEntries capacity es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    rw [QpackBefore.fitEntries, fitEntries, Admission.trimOldest_cons, ← fitEntries, ← ih]
    rfl

theorem resize_eq (t : Table) (capacity : Nat) :
    QpackBefore.Table.resize t capacity = t.resize capacity := by
  simp only [QpackBefore.Table.resize, Table.resize, fitEntries_eq]

theorem insert_eq (t : Table) (f : FieldLine) : QpackBefore.Table.insert t f = t.insert f := by
  simp only [QpackBefore.Table.insert, Table.insert, fitEntries_eq]

theorem evictable_iff (q : QpackState) (a : Nat) : QpackBefore.Evictable q a ↔ Evictable q a :=
  Iff.rfl

end Http3Engine.QpackEquivalence

/-! ## The positional view's definitions are the engine table's -/

namespace Qpack.QpackEquivalence

open Http3Engine.Refinement (tableView tableOf)

theorem size_eq (t : DynTable) : QpackBefore.DynTable.size t = t.size :=
  (DynTable.size_eq_sum t).symm

theorem getAbs_eq (t : DynTable) (a : Nat) : QpackBefore.DynTable.getAbs t a = t.getAbs a :=
  (DynTable.getAbs_eq_entry t a).symm

theorem getRel_eq (t : DynTable) (r : Nat) : QpackBefore.DynTable.getRel t r = t.getRel r :=
  (DynTable.getRel_eq_entry t r).symm

theorem evictUntil_eq (limit : Nat) (es : List Entry) :
    QpackBefore.evictUntil limit es = evictUntil limit es := by
  have loop : ∀ fuel es, es.length ≤ fuel →
      QpackBefore.evictUntil.go limit fuel es = Admission.keepNewest Entry.size limit es := by
    intro fuel
    induction fuel with
    | zero =>
      intro es enough
      rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp enough)]
      rfl
    | succ fuel ih =>
      intro es enough
      rw [QpackBefore.evictUntil.go]
      split
      · rename_i fits
        exact (Admission.keepNewest_of_charge_le Entry.size fits).symm
      · rename_i over
        rw [ih es.dropLast (by simp only [List.length_dropLast]; omega)]
        exact Admission.keepNewest_dropLast Entry.size (by simp only [Admission.charge]; omega)
  exact loop es.length es (Nat.le_refl _)

theorem evictedFor_eq (t : DynTable) (limit : Nat) :
    QpackBefore.DynTable.evictedFor t limit = t.evictedFor limit := by
  simp only [QpackBefore.DynTable.evictedFor, DynTable.evictedFor, evictUntil_eq]

theorem setCapacity_eq (t : DynTable) (c : Nat) :
    QpackBefore.DynTable.setCapacity t c = t.setCapacity c := by
  rw [DynTable.setCapacity, Http3Engine.Refinement.view_resize, Http3Engine.Refinement.view_tableOf,
    QpackBefore.DynTable.setCapacity, evictUntil_eq]

/-- Equal wherever it is used: on an entry that fits the capacity. -/
theorem insert_eq (t : DynTable) (e : Entry) (fits : e.size ≤ t.capacity) :
    QpackBefore.DynTable.insert t e = t.insert e := by
  rw [DynTable.insert, Http3Engine.Refinement.view_insert (tableOf t) ⟨e.name, e.value, false⟩ fits,
    Http3Engine.Refinement.view_tableOf, QpackBefore.DynTable.insert, evictUntil_eq]
  rfl

theorem insertedEntry_eq (t : DynTable) (i : EncoderInstr) :
    QpackBefore.insertedEntry t i = insertedEntry t i := by
  cases i with
  | insertNameRef r v => cases r <;> simp only [QpackBefore.insertedEntry, insertedEntry, getRel_eq]
  | _ => simp only [QpackBefore.insertedEntry, insertedEntry, getRel_eq]

theorem applyEncoderInstr_eq (maxCapacity : Nat) (t : DynTable) (i : EncoderInstr) :
    QpackBefore.applyEncoderInstr maxCapacity t i = applyEncoderInstr maxCapacity t i := by
  by_cases zero : maxCapacity = 0
  · simp [QpackBefore.applyEncoderInstr, applyEncoderInstr, zero]
  · cases i with
    | setCapacity c =>
      simp only [QpackBefore.applyEncoderInstr, applyEncoderInstr, zero, ↓reduceIte, setCapacity_eq]
    | insertNameRef r v =>
      simp only [QpackBefore.applyEncoderInstr, applyEncoderInstr, zero, ↓reduceIte, insertedEntry_eq]
      cases insertedEntry t (.insertNameRef r v) with
      | none => rfl
      | some e => by_cases fits : e.size ≤ t.capacity <;> simp [fits, insert_eq t e]
    | insertLiteral n v =>
      simp only [QpackBefore.applyEncoderInstr, applyEncoderInstr, zero, ↓reduceIte, insertedEntry_eq]
      cases insertedEntry t (.insertLiteral n v) with
      | none => rfl
      | some e => by_cases fits : e.size ≤ t.capacity <;> simp [fits, insert_eq t e]
    | duplicate r =>
      simp only [QpackBefore.applyEncoderInstr, applyEncoderInstr, zero, ↓reduceIte, insertedEntry_eq]
      cases insertedEntry t (.duplicate r) with
      | none => rfl
      | some e => by_cases fits : e.size ≤ t.capacity <;> simp [fits, insert_eq t e]

theorem evictable_iff (st : EncoderState) (a : Nat) :
    QpackBefore.EncoderState.evictable st a ↔ st.evictable a :=
  Iff.rfl

end Qpack.QpackEquivalence

/-! ## The representation bijection on reachable tables -/

namespace Http3Engine.Refinement

/-- RFC 9204 sections 3.2.4 and 7.1.3: an engine table the encoder
instructions can produce. Its live identities are consecutive and end at
Insert Count minus one (`TableOrder`), and its entries carry no N bit. -/
def TableReachable (table : Table) : Prop :=
  TableOrder table ∧ ∀ entry ∈ table.entries, entry.field.neverIndex = false

/-- Every accepted encoder instruction resizes the table or inserts one
field. -/
theorem applyEncoder_resize_or_insert {table next : Table} {staticTable : List FieldLine}
    {maximum : Nat} {instruction : EncoderInstr}
    (accepted : applyEncoder staticTable maximum table instruction = some next) :
    (∃ capacity, next = table.resize capacity) ∨ ∃ field, next = table.insert field := by
  cases instruction <;> simp only [Http3Engine.applyEncoder] at accepted
  all_goals split at accepted
  all_goals try contradiction
  case setCapacity.isFalse capacity nonzero =>
    split at accepted
    · cases accepted; exact .inl ⟨capacity, rfl⟩
    · contradiction
  case insertLiteral.isFalse nameBytes value nonzero =>
    split at accepted
    · cases accepted; exact .inr ⟨_, rfl⟩
    · contradiction
  case insertNameRef.isFalse reference value nonzero =>
    cases found : nameReference staticTable table reference <;>
      simp only [found, Option.bind_eq_bind, Option.bind] at accepted
    · contradiction
    · split at accepted
      · cases accepted; exact .inr ⟨_, rfl⟩
      · contradiction
  case duplicate.isFalse index nonzero =>
    cases found : nameReference staticTable table (.dynamic index) <;>
      simp only [found, Option.bind_eq_bind, Option.bind] at accepted
    · contradiction
    · split at accepted
      · cases accepted; exact .inr ⟨_, rfl⟩
      · contradiction

theorem TableReachable.empty : TableReachable ({} : Table) :=
  ⟨TableOrder.empty, by simp⟩

theorem TableReachable.applyEncoder {table next : Table} (valid : TableReachable table)
    {staticTable : List FieldLine} {maximum : Nat} {instruction : EncoderInstr}
    (accepted : applyEncoder staticTable maximum table instruction = some next) :
    TableReachable next := by
  refine ⟨valid.1.applyEncoder accepted, ?_⟩
  rcases applyEncoder_resize_or_insert accepted with ⟨capacity, rfl⟩ | ⟨field, rfl⟩
  · intro entry member
    exact valid.2 entry ((fit_entries_suffix capacity table.entries).subset member)
  · intro entry member
    have kept := (fit_entries_suffix table.capacity
      (table.entries ++ [⟨table.insertCount, { field with neverIndex := false }⟩])).subset member
    rcases List.mem_append.mp kept with old | new
    · exact valid.2 entry old
    · rw [List.mem_singleton.mp new]

private theorem zipWith_entries (es : List Entry) (bare : ∀ e ∈ es, e.field.neverIndex = false) :
    List.zipWith (fun absolute (e : Qpack.Entry) => (⟨absolute, ⟨e.name, e.value, false⟩⟩ : Entry))
      (es.map Entry.absolute) (es.map entryView) = es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, List.zipWith_cons_cons,
      ih (fun x member => bare x (List.mem_cons_of_mem e member))]
    obtain ⟨absolute, ⟨key, value, never⟩⟩ := e
    have : never = false := bare _ (List.mem_cons_self ..)
    subst this
    rfl

/-- On reachable tables the reconstruction inverts the view. -/
theorem tableOf_view {table : Table} (valid : TableReachable table) :
    tableOf (tableView table) = table := by
  obtain ⟨capacity, count, entries⟩ := table
  have ordered := valid.1.2
  simp only at ordered
  simp only [tableOf, tableView, List.length_map, List.length_reverse, List.map_reverse,
    List.reverse_reverse, ← ordered, zipWith_entries entries valid.2]

private theorem zipWith_order (start : Nat) (es : List Qpack.Entry) :
    (List.zipWith (fun absolute (e : Qpack.Entry) => (⟨absolute, ⟨e.name, e.value, false⟩⟩ : Entry))
      (List.range' start es.length) es).map Entry.absolute = List.range' start es.length ∧
    ∀ entry ∈ List.zipWith (fun absolute (e : Qpack.Entry) => (⟨absolute, ⟨e.name, e.value, false⟩⟩ : Entry))
      (List.range' start es.length) es, entry.field.neverIndex = false := by
  induction es generalizing start with
  | nil => simp
  | cons e rest ih =>
    obtain ⟨order, bare⟩ := ih (start + 1)
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons, List.range'_succ, List.zipWith_cons_cons, List.map_cons, order]
    · simp only [List.length_cons, List.range'_succ, List.zipWith_cons_cons, List.mem_cons]
      rintro entry (rfl | member)
      · rfl
      · exact bare entry member

/-- A view that has not lost more entries than were inserted describes a
reachable table. -/
theorem tableOf_reachable {t : Qpack.DynTable} (bounded : t.entries.length ≤ t.insertCount) :
    TableReachable (tableOf t) := by
  have shape := zipWith_order (t.insertCount - t.entries.length) t.entries.reverse
  rw [List.length_reverse] at shape
  have length : (tableOf t).entries.length = t.entries.length := by
    simp [tableOf]
  refine ⟨⟨?_, ?_⟩, shape.2⟩
  · rw [length]; exact bounded
  · rw [length]; exact shape.1

/-- The view of a reachable table has not lost more entries than were
inserted. -/
theorem view_bounded {table : Table} (valid : TableReachable table) :
    (tableView table).entries.length ≤ (tableView table).insertCount := by
  simpa [tableView] using valid.1.1

end Http3Engine.Refinement

#print axioms Http3Engine.QpackEquivalence.fitEntries_eq
#print axioms Qpack.QpackEquivalence.evictUntil_eq
#print axioms Qpack.QpackEquivalence.insert_eq
#print axioms Qpack.QpackEquivalence.applyEncoderInstr_eq
#print axioms Http3Engine.Refinement.TableReachable.applyEncoder
#print axioms Http3Engine.Refinement.tableOf_view
#print axioms Http3Engine.Refinement.tableOf_reachable
