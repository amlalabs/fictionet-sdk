import Http2EngineSpec.HpackWork

namespace Hpack.Work

/-- A table that already fits loses no entry under the prefix pass. -/
theorem eviction_keeps_fitting (limit : Nat) (table : List Field)
    (fits : tableSize table ≤ limit) : evictTo limit table = table := by
  rw [evictTo_eq_keepNewest]
  exact Admission.keepNewest_of_charge_le entrySize fits

/-- While a table is over capacity, removing its oldest entry does not
    change the selected longest fitting newest-first prefix. -/
theorem eviction_dropLast (limit : Nat) (table : List Field)
    (over : limit < tableSize table) : evictTo limit table.dropLast = evictTo limit table := by
  rw [evictTo_eq_keepNewest, evictTo_eq_keepNewest]
  exact Admission.keepNewest_dropLast entrySize over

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
