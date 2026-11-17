import Http2EngineSpec.HpackWork

namespace Hpack.Work

/-- A table that already fits loses no entry under the prefix pass. -/
theorem eviction_keeps_fitting (limit : Nat) (table : List Field)
    (fits : tableSize table ≤ limit) : evictTo limit table = table := by
  induction table generalizing limit with
  | nil => rfl
  | cons field rest ih =>
    have sizes : entrySize field + tableSize rest ≤ limit := fits
    have head : entrySize field ≤ limit := by omega
    have tail : tableSize rest ≤ limit - entrySize field := by omega
    simp only [evictTo, evictPrefix, head, ↓reduceIte]
    change field :: evictTo (limit - entrySize field) rest = field :: rest
    rw [ih _ tail]

/-- While a table is over capacity, removing its oldest entry does not
    change the selected longest fitting newest-first prefix. -/
theorem eviction_dropLast (limit : Nat) (table : List Field)
    (over : limit < tableSize table) : evictTo limit table.dropLast = evictTo limit table := by
  induction table generalizing limit with
  | nil => simp [tableSize] at over
  | cons field rest ih =>
    cases rest with
    | nil =>
      have large : ¬ entrySize field ≤ limit := by
        simp only [tableSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero] at over
        omega
      simp [evictTo, evictPrefix, large]
    | cons next tail =>
      rw [List.dropLast_cons_cons]
      by_cases fits : entrySize field ≤ limit
      · have remainder : limit - entrySize field < tableSize (next :: tail) := by
          change limit < entrySize field + tableSize (next :: tail) at over
          omega
        simp only [evictTo, evictPrefix, fits, ↓reduceIte]
        change field :: evictTo (limit - entrySize field) (next :: tail).dropLast =
          field :: evictTo (limit - entrySize field) (next :: tail)
        rw [ih _ remainder]
      · simp [evictTo, evictPrefix, fits]

/-- The original oldest-entry loop and the single prefix pass select the
    same table for arbitrary inputs whenever the loop has enough fuel. -/
theorem eviction_loop_eq (limit fuel : Nat) (table : List Field)
    (enough : table.length ≤ fuel) : evictLoop limit fuel table = evictTo limit table := by
  induction fuel generalizing table with
  | zero =>
    have empty : table = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
    subst table
    rfl
  | succ fuel ih =>
    simp only [evictLoop]
    split
    · rename_i fits
      exact (eviction_keeps_fitting limit table fits).symm
    · rename_i over
      rw [ih table.dropLast (by simp only [List.length_dropLast]; omega)]
      exact eviction_dropLast limit table (by omega)

/-- Replacing repeated table-size/dropLast rescans preserves the previous
    eviction result exactly, rather than merely producing some bounded table. -/
theorem eviction_equivalent (limit : Nat) (table : List Field) :
    evictTo limit table = evictLoop limit table.length table :=
  (eviction_loop_eq limit table.length table (Nat.le_refl _)).symm

#print axioms eviction_equivalent

end Hpack.Work
