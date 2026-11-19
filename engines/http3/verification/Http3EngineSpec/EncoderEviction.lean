import Http3EngineSpec.EncoderTableOrder

namespace Http3Engine.Refinement

theorem TableOrder.evicted_removed {table : Table} (valid : TableOrder table)
    {capacity absolute : Nat} (removed : absolute ∈ (tableView table).evictedFor capacity) :
    ∃ entry ∈ table.entries, entry.absolute = absolute ∧ entry ∉ fitEntries capacity table.entries := by
  rw [valid.evicted_indices] at removed
  obtain ⟨entry, taken, identity⟩ := List.mem_map.mp removed
  refine ⟨entry, List.mem_of_mem_take taken, identity, ?_⟩
  have distinct : (table.entries.take (table.entries.length - (fitEntries capacity table.entries).length) ++
      table.entries.drop (table.entries.length - (fitEntries capacity table.entries).length)).Nodup := by
    rw [List.take_append_drop]
    exact valid.distinct
  intro retained
  rw [fitEntries, Admission.trimOldest_eq_drop, ← fitEntries] at retained
  exact List.disjoint_left.mp distinct.disjoint taken retained

theorem fit_entries_append (entries : List Entry) (entry : Entry) (capacity : Nat)
    (fits : entry.size ≤ capacity) :
    fitEntries capacity (entries ++ [entry]) = fitEntries (capacity - entry.size) entries ++ [entry] :=
  Admission.trimOldest_append_of_le Entry.size entries fits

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
