import Http3EngineSpec.EncoderTableOrder

namespace Http3Engine.Refinement

theorem TableOrder.evicted_removed {table : Table} (valid : TableOrder table)
    {capacity absolute : Nat} (removed : absolute ∈ (tableView table).evictedFor capacity) :
    ∃ entry ∈ table.entries, entry.absolute = absolute ∧ entry ∉ fitEntries capacity table.entries := by
  rw [valid.evicted_indices] at removed
  obtain ⟨entry, taken, identity⟩ := List.mem_map.mp removed
  refine ⟨entry, List.mem_of_mem_take taken, identity, ?_⟩
  have suffix := fit_entries_suffix capacity table.entries
  have distinct : (table.entries.take (table.entries.length - (fitEntries capacity table.entries).length) ++
      table.entries.drop (table.entries.length - (fitEntries capacity table.entries).length)).Nodup := by
    rw [List.take_append_drop]
    exact valid.distinct
  intro retained
  rw [List.suffix_iff_eq_drop.mp suffix] at retained
  exact List.disjoint_left.mp distinct.disjoint taken retained

theorem fit_entries_append (entries : List Entry) (entry : Entry) (capacity : Nat)
    (fits : entry.size ≤ capacity) :
    fitEntries capacity (entries ++ [entry]) = fitEntries (capacity - entry.size) entries ++ [entry] := by
  induction entries with
  | nil => simp [fitEntries, fits]
  | cons first rest ih =>
      have same : ((first :: (rest ++ [entry])).map Entry.size).sum ≤ capacity ↔
          ((first :: rest).map Entry.size).sum ≤ capacity - entry.size := by
        simp only [List.map_cons, List.map_append, List.map_nil, List.sum_cons,
          List.sum_append, List.sum_nil, Nat.add_zero]
        omega
      simp only [List.cons_append, fitEntries]
      by_cases within : ((first :: rest).map Entry.size).sum ≤ capacity - entry.size
      · rw [ite_eq_left (same.mpr within), ite_eq_left within]
        rfl
      · rw [ite_eq_right (fun h => within (same.mp h)), ite_eq_right within, ih]

theorem encoding_resize_eviction {state : QpackState} (ordered : TableOrder state.encoding)
    {capacity : Nat} (safe : EvictionAllowed state (state.encoding.resize capacity))
    {settings : Settings} :
    ∀ absolute ∈ (tableView state.encoding).evictedFor capacity,
      (encoderView settings state).evictable absolute := by
  intro absolute removed
  obtain ⟨entry, member, identity, absent⟩ := ordered.evicted_removed removed
  rw [← identity]
  exact safe entry member absent

theorem encoding_insert_eviction {state : QpackState} (ordered : TableOrder state.encoding)
    {field : FieldLine} (fits : field.name.length + field.value.length + 32 ≤ state.encoding.capacity)
    (safe : EvictionAllowed state (state.encoding.insert field)) {settings : Settings} :
    ∀ absolute ∈ (tableView state.encoding).evictedFor
        (state.encoding.capacity - (field.name.length + field.value.length + 32)),
      (encoderView settings state).evictable absolute := by
  intro absolute removed
  obtain ⟨entry, member, identity, absent⟩ := ordered.evicted_removed removed
  rw [← identity]
  apply safe entry member
  simp only [Table.insert, fit_entries_append state.encoding.entries
    ⟨state.encoding.insertCount, { field with neverIndex := false }⟩ state.encoding.capacity fits,
    List.mem_append, List.mem_singleton, not_or]
  refine ⟨absent, ?_⟩
  intro same
  have previous := ordered.entry_before_count member
  have equal := congrArg Entry.absolute same
  simp only at equal
  omega

#print axioms TableOrder.evicted_removed
#print axioms encoding_resize_eviction
#print axioms encoding_insert_eviction

end Http3Engine.Refinement
