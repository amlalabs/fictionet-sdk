import Http3EngineSpec.QpackRefinement

namespace Http3Engine.Refinement

/-- The engine stores insertion identities explicitly, whereas QPACK
derives them from positions. Reachable entries must have the same identities
in both representations, including after FIFO eviction (RFC 9204 3.2.4). -/
def TableOrder (table : Table) : Prop :=
  table.entries.length ≤ table.insertCount ∧
    table.entries.map Entry.absolute =
      List.range' (table.insertCount - table.entries.length) table.entries.length

theorem fit_entries_suffix (capacity : Nat) (entries : List Entry) :
    fitEntries capacity entries <:+ entries := by
  induction entries with
  | nil => exact ⟨[], rfl⟩
  | cons entry rest ih =>
      unfold fitEntries
      split
      · exact ⟨[], rfl⟩
      · exact ih.trans ⟨[entry], rfl⟩

theorem ordered_suffix {count : Nat} {entries suffix : List Entry}
    (bounded : entries.length ≤ count)
    (ordered : entries.map Entry.absolute = List.range' (count - entries.length) entries.length)
    (retained : suffix <:+ entries) :
    suffix.length ≤ count ∧
      suffix.map Entry.absolute = List.range' (count - suffix.length) suffix.length := by
  have shorter := retained.length_le
  refine ⟨Nat.le_trans shorter bounded, ?_⟩
  have same := List.suffix_iff_eq_drop.mp retained
  calc
    suffix.map Entry.absolute = (entries.map Entry.absolute).drop (entries.length - suffix.length) := by
      conv_lhs => rw [same, List.map_drop]
    _ = List.range' (count - suffix.length) suffix.length := by
      rw [ordered, List.drop_range']
      congr 1 <;> omega

theorem TableOrder.empty : TableOrder ({} : Table) := by simp [TableOrder]

theorem TableOrder.resize {table : Table} (valid : TableOrder table) (capacity : Nat) :
    TableOrder (table.resize capacity) :=
  ordered_suffix valid.1 valid.2 (fit_entries_suffix capacity table.entries)

theorem TableOrder.insert {table : Table} (valid : TableOrder table) (field : FieldLine) :
    TableOrder (table.insert field) := by
  have countBound := valid.1
  have bounded : (table.entries ++ [(⟨table.insertCount, { field with neverIndex := false }⟩ : Entry)]).length ≤
      table.insertCount + 1 := by simp only [List.length_append, List.length_singleton]; omega
  have ordered : (table.entries ++ [(⟨table.insertCount, { field with neverIndex := false }⟩ : Entry)]).map Entry.absolute =
      List.range' (table.insertCount + 1 - (table.entries.length + 1)) (table.entries.length + 1) := by
    rw [List.map_append, valid.2]
    simp only [List.map_cons, List.map_nil, Nat.add_sub_add_right, List.range'_1_concat]
    congr 2
    omega
  exact ordered_suffix bounded (by simpa only [Table.insert, List.length_append, List.length_singleton] using ordered)
    (fit_entries_suffix table.capacity (table.entries ++ [(⟨table.insertCount, { field with neverIndex := false }⟩ : Entry)]))

theorem TableOrder.applyEncoder {table next : Table} (valid : TableOrder table)
    {staticTable : List FieldLine} {maximum : Nat} {instruction : EncoderInstr}
    (accepted : applyEncoder staticTable maximum table instruction = some next) : TableOrder next := by
  cases instruction <;> simp only [Http3Engine.applyEncoder] at accepted
  all_goals split at accepted
  all_goals try contradiction
  case setCapacity.isFalse capacity nonzero =>
    split at accepted
    · cases accepted; exact valid.resize capacity
    · contradiction
  case insertLiteral.isFalse nameBytes value nonzero =>
    split at accepted
    · cases accepted; exact valid.insert _
    · contradiction
  case insertNameRef.isFalse reference value nonzero =>
    cases found : nameReference staticTable table reference <;> simp only [found, Option.bind_eq_bind, Option.bind] at accepted
    · contradiction
    · split at accepted
      · cases accepted; exact valid.insert _
      · contradiction
  case duplicate.isFalse index nonzero =>
    cases found : nameReference staticTable table (.dynamic index) <;> simp only [found, Option.bind_eq_bind, Option.bind] at accepted
    · contradiction
    · split at accepted
      · cases accepted; exact valid.insert _
      · contradiction

theorem TableOrder.entry_before_count {table : Table} (valid : TableOrder table)
    {entry : Entry} (member : entry ∈ table.entries) : entry.absolute < table.insertCount := by
  have indexed : entry.absolute ∈ table.entries.map Entry.absolute := List.mem_map_of_mem member
  rw [valid.2, List.mem_range'] at indexed
  have countBound := valid.1
  omega

theorem TableOrder.distinct {table : Table} (valid : TableOrder table) : table.entries.Nodup := by
  apply List.Nodup.of_map Entry.absolute
  rw [valid.2]
  exact List.nodup_range'

theorem TableOrder.evicted_indices {table : Table} (valid : TableOrder table) (capacity : Nat) :
    (tableView table).evictedFor capacity =
      (table.entries.take (table.entries.length - (fitEntries capacity table.entries).length)).map Entry.absolute := by
  have shorter := (fit_entries_suffix capacity table.entries).length_le
  simp only [Qpack.DynTable.evictedFor, Qpack.DynTable.dropped, tableView,
    List.length_map, List.length_reverse, evict_entries]
  rw [List.map_take, valid.2, List.take_range'_of_length_ge (by omega)]

#print axioms TableOrder.applyEncoder
#print axioms TableOrder.evicted_indices

end Http3Engine.Refinement
