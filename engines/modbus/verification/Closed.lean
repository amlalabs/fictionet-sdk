import Opened
import Derived

open Aeneas Aeneas.Std Result
open fictionet_engine_modbus

namespace ModbusClosed

/-- Closing returns normally, leaves the fresh-handle summary unchanged,
and removes only the row selected by the shared table search. -/
theorem closed_spec {C : Usize} (s : Connections C) (id : U64) :
    ∃ found next, Connections.closed s id = ok (found, next) ∧
      next.next_connection = s.next_connection ∧
      (found = false → next = s) ∧
      (found = true → ∃ j,
        s.rows.rows.val.findIdx? (TableProofs.hit (fun k => decide (id = k))) = some j ∧
        next.rows.rows.val = s.rows.rows.val.set j none) := by
  have hp : TableProofs.Pure Handle.Insts.Fictionet_coreTableMatchesU64 id
      (fun k => decide (id = k)) := by
    intro k
    exact ModbusDerived.handle_matches_spec id k
  obtain ⟨row, hat, hav⟩ := TableProofs.find_spec
    Handle.Insts.Fictionet_coreTableMatchesU64 s.rows id (fun k => decide (id = k)) hp
  unfold Connections.closed
  simp only [hat, bind_ok]
  cases row with
  | none =>
    exact ⟨false, s, rfl, rfl, by simp, by simp⟩
  | some i =>
    have hj : s.rows.rows.val.findIdx? (TableProofs.hit (fun k => decide (id = k))) =
        some i.val := by simpa using hav.symm
    obtain ⟨hlen, hit, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
    have hentry : (s.rows.rows.val[i.val]?).bind _root_.id ≠ none := by
      rw [List.getElem?_eq_getElem hlen]
      cases hrow : s.rows.rows.val[i.val] with
      | none => simp [TableProofs.hit, hrow] at hit
      | some e => simp
    obtain ⟨rows, hr, hrows⟩ := TableProofs.remove_spec s.rows i
    simp only [hr, bind_ok]
    cases entry : (s.rows.rows.val[i.val]?).bind _root_.id with
    | none =>
      exact False.elim (hentry entry)
    | some e =>
      refine ⟨true, { s with rows := rows }, rfl, rfl, by simp, ?_⟩
      intro _
      exact ⟨i.val, hj, hrows⟩

#print axioms closed_spec

end ModbusClosed
