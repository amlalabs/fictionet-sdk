import Http2EngineSpec.ContextMemory

namespace Hpack.Work

/-- Work returned by the eviction operation used by HPACK is linear in the
    stored table's RFC allocation measure, even for an initially oversized
    table. A field contributes its name/value octets and entry overhead. -/
theorem eviction_work (limit : Nat) (table : List Field) :
    (evictPrefix limit table).2 ≤ tableSize table + 1 := by
  induction table generalizing limit with
  | nil => simp [evictPrefix, tableSize]
  | cons field rest ih =>
    simp only [evictPrefix]
    split
    · have bound := ih (limit - entrySize field)
      simp only [tableSize, List.map_cons, List.sum_cons] at bound ⊢
      omega
    · simp only [tableSize, List.map_cons, List.sum_cons]
      omega

/-- Eviction preserves field order and removes an oldest suffix. -/
theorem eviction_prefix (limit : Nat) (table : List Field) :
    ∃ removed, table = evictTo limit table ++ removed := by
  induction table generalizing limit with
  | nil => exact ⟨[], rfl⟩
  | cons field rest ih =>
    simp only [evictTo, evictPrefix]
    split
    · obtain ⟨removed, same⟩ := ih (limit - entrySize field)
      exact ⟨removed, congrArg (List.cons field) same⟩
    · exact ⟨field :: rest, rfl⟩

/-- If any field is removed, the next oldest candidate would exceed the
    capacity. This and `eviction_prefix` characterize RFC 7541 eviction. -/
theorem eviction_maximal (limit : Nat) (table : List Field) :
    ∀ field rest, table = evictTo limit table ++ field :: rest →
      limit < tableSize (evictTo limit table) + entrySize field := by
  induction table generalizing limit with
  | nil => simp [evictTo, evictPrefix]
  | cons head tail ih =>
    unfold evictTo
    simp only [evictPrefix]
    split
    · rename_i fits
      intro field rest same
      have eq : tail = evictTo (limit - entrySize head) tail ++ field :: rest :=
        List.cons.inj same |>.2
      have bound := ih (limit - entrySize head) field rest eq
      simp only [tableSize, List.map_cons, List.sum_cons]
      change limit < entrySize head + tableSize (evictTo (limit - entrySize head) tail) +
        entrySize field
      omega
    · intro field rest same
      have eq : head = field := List.cons.inj same |>.1
      subst field
      simp only [tableSize, List.map_nil, List.sum_nil, Nat.zero_add]
      omega

#print axioms eviction_work
#print axioms eviction_prefix
#print axioms eviction_maximal

end Hpack.Work
