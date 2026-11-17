import LinkNeighbor

open Aeneas Aeneas.Std Result fictionet_engine_link

namespace LinkNeighborIsolation

theorem find_row {B : Type} {N Q : Usize}
    (rows : fictionet_core.table.Table (Array U8 16#usize) (neighbor.Neighbor B Q) N)
    (address : Array U8 16#usize) (index : Usize)
    (call : fictionet_core.table.Table.find
      neighbor.Exact.Insts.Fictionet_coreTableMatchesArrayU816 rows address = ok (some index)) :
    ∃ key entry, rows.rows.val[index.val]? = some (some (key, entry)) ∧ address.val = key.val := by
  obtain ⟨result, lookup, meaning⟩ := TableProofs.find_spec
    neighbor.Exact.Insts.Fictionet_coreTableMatchesArrayU816 rows address
    (fun key => address.val == key.val) (LinkNeighbor.exact_matches address)
  have same : result = some index := by simpa only [call, ok.injEq] using lookup.symm
  rw [same] at meaning
  have found : rows.rows.val.findIdx? (TableProofs.hit (fun key => address.val == key.val)) =
      some index.val := meaning.symm
  obtain ⟨inside, hit, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  cases row : rows.rows.val[index.val] with
  | none => simp [TableProofs.hit, row] at hit
  | some pair =>
    obtain ⟨key, entry⟩ := pair
    exact ⟨key, entry, by simp only [List.getElem?_eq_getElem inside, row],
      by simpa only [TableProofs.hit, row, beq_iff_eq] using hit⟩

/-- Forward progress for one address preserves the lookup and entire
neighbor value of every distinct address. -/
theorem confirm_other {B : Type} {N Q : Usize}
    (store : neighbor.Neighbors B N Q) (keys : List (Array U8 16#usize))
    (held : QueueProofs.Holds store.order keys) (address other : Array U8 16#usize)
    (different : address ≠ other) (now : U64) (reachable : U32) :
    ∃ next, neighbor.Neighbors.confirm store address now reachable = ok next ∧
      fictionet_core.table.Table.find neighbor.Exact.Insts.Fictionet_coreTableMatchesArrayU816
        next.rows other =
        fictionet_core.table.Table.find neighbor.Exact.Insts.Fictionet_coreTableMatchesArrayU816
          store.rows other ∧
      ∀ index, fictionet_core.table.Table.find
        neighbor.Exact.Insts.Fictionet_coreTableMatchesArrayU816 store.rows other = ok (some index) →
        fictionet_core.table.Table.get next.rows index = fictionet_core.table.Table.get store.rows index := by
  obtain ⟨next, call, sameKeys, _, isolated⟩ :=
    LinkNeighbor.confirm_total store keys held address now reachable
  have searches := TableProofs.find_reads_keys
    neighbor.Exact.Insts.Fictionet_coreTableMatchesArrayU816 other
    (fun key => other.val == key.val) (LinkNeighbor.exact_matches other)
    next.rows store.rows sameKeys
  refine ⟨next, call, searches, ?_⟩
  intro index lookup
  have unchanged : next.rows.rows.val[index.val]? = store.rows.rows.val[index.val]? := by
    apply isolated index.val
    intro selected selectedCall equal
    obtain ⟨key, entry, selectedRow, selectedKey⟩ := find_row store.rows address selected selectedCall
    obtain ⟨otherKey, otherEntry, otherRow, otherValue⟩ := find_row store.rows other index lookup
    rw [equal] at otherRow
    have pair := Option.some.inj (Option.some.inj (selectedRow.symm.trans otherRow))
    have keyEqual : key = otherKey := congrArg Prod.fst pair
    apply different
    apply Aeneas.Std.Array.ext address other
    exact selectedKey.trans ((congrArg Aeneas.Std.Array.val keyEqual).trans otherValue.symm)
  rw [TableProofs.get_spec next.rows index, TableProofs.get_spec store.rows index, unchanged]

#print axioms confirm_other

end LinkNeighborIsolation
