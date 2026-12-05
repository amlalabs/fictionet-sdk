import FictionetEngineDns
import DnsEngine.Record.Resolver

/-! # The resolver with one lookup row written back

The resolver's steps that change one lookup (`spend`, `restart`,
`retry_classic`, …) read the row in slot `slot` with `index_mut_usize` and
write it back. `withRow s slot row` is the resolver after that write; it
changes the `lookups` part only, and of it the row at `slot` only. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

variable {L S A C Q P X : Usize}

/-- The resolver `s` with the lookup row in slot `slot` set to `row`. -/
def withRow (s : Dns L S A C Q P X) (slot : Usize) (row : Pending S A) : Dns L S A C Q P X :=
  { s with lookups := { s.lookups with rows := Std.Array.set s.lookups.rows slot row } }

/-- Writing a row back keeps every part but `lookups`. -/
theorem withRow_same (s : Dns L S A C Q P X) (slot : Usize) (row : Pending S A) :
    ∀ p, p ∉ [DnsPart.lookups] → p.Same s (withRow s slot row) := by
  unfold withRow; dns_same

theorem withRow_order (s : Dns L S A C Q P X) (slot : Usize) (row : Pending S A) :
    (withRow s slot row).lookups.order = s.lookups.order := rfl

theorem withRow_count (s : Dns L S A C Q P X) (slot : Usize) (row : Pending S A) :
    (withRow s slot row).lookups.count = s.lookups.count := rfl

theorem withRow_rows (s : Dns L S A C Q P X) (slot : Usize) (row : Pending S A) :
    (withRow s slot row).lookups.rows = Std.Array.set s.lookups.rows slot row := rfl

/-- The row just written reads back. -/
theorem withRow_index (s : Dns L S A C Q P X) (slot : Usize) (row : Pending S A)
    (h : slot.val < L.val) :
    Array.index_usize (withRow s slot row).lookups.rows slot = ok row := by
  have hl : slot.val < (Std.Array.set s.lookups.rows slot row).val.length := by
    simp [Std.Array.set_val_eq]; exact h
  simp [withRow, Array.index_usize, Std.Array.set_val_eq, h]

/-- The other rows are kept. -/
theorem withRow_index_ne (s : Dns L S A C Q P X) (slot j : Usize) (row : Pending S A)
    (h : j.val ≠ slot.val) :
    Array.index_usize (withRow s slot row).lookups.rows j =
      Array.index_usize s.lookups.rows j := by
  simp [withRow, Array.index_usize, Std.Array.set_val_eq, Ne.symm h]

/-- Writing back the row the slot holds changes nothing. -/
theorem withRow_self (s : Dns L S A C Q P X) (slot : Usize) (row : Pending S A)
    (h : Array.index_usize s.lookups.rows slot = ok row) : withRow s slot row = s := by
  have hget : s.lookups.rows.val[slot.val]? = some row := by
    simp only [Array.index_usize] at h
    split at h <;> simp_all
  have hrows : Std.Array.set s.lookups.rows slot row = s.lookups.rows := by
    apply Std.Array.ext
    simp only [Std.Array.set_val_eq]
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_set]
    by_cases hi : slot.val = i
    · subst hi
      have hlt : slot.val < s.lookups.rows.val.length := by
        rcases Nat.lt_or_ge slot.val s.lookups.rows.val.length with h' | h'
        · exact h'
        · rw [List.getElem?_eq_none h'] at hget; cases hget
      have hL : slot.val < L.val := by have := s.lookups.rows.property; omega
      rw [List.getElem?_eq_getElem hlt] at hget
      simp [hL, (Option.some.inj hget).symm]
    · simp [hi]
  simp only [withRow, hrows]

/-- Two writes to the same slot are the last one. -/
theorem withRow_withRow (s : Dns L S A C Q P X) (slot : Usize) (row row' : Pending S A) :
    withRow (withRow s slot row) slot row' = withRow s slot row' := by
  simp only [withRow]
  congr 2
  exact Std.Array.ext _ _ (by simp [Std.Array.set_val_eq])

/-- `index_mut_usize` on the rows answers the row and the write back. -/
theorem rows_index_mut (s : Dns L S A C Q P X) (slot : Usize) (row : Pending S A)
    (h : Array.index_usize s.lookups.rows slot = ok row) :
    Array.index_mut_usize s.lookups.rows slot = ok (row, Std.Array.set s.lookups.rows slot) := by
  simp [Array.index_mut_usize, h]

end DnsEffect.Lib
