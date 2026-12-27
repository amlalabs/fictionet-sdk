import FictionetEngineHttp1.Groups.RequestFacts
import Table

open Aeneas Aeneas.Std Result fictionet_engine_http1
open fictionet_core.table

namespace Http1AcceptanceFirstExchange

theorem insert_get_mut (t : Table U64 (Exchange Unit) 1#usize) (value : Exchange Unit)
    (created : Table.new U64 (Exchange Unit) 1#usize = ok t) :
    ∃ next back,
      Table.insert t 0#u64 value = ok (.Ok 0#usize, next) ∧
      Table.get_mut next 0#usize = ok (some value, back) := by
  obtain ⟨fresh, freshRun, freshRows⟩ := TableProofs.new_spec U64 (Exchange Unit) 1#usize
  have same := Result.ok_injective (freshRun.symm.trans created)
  subst t
  have empty : fresh.rows.val = [none] := by simpa using freshRows
  obtain ⟨answer, next, inserted, placement⟩ := TableProofs.insert_spec fresh 0#u64 value
  rw [empty] at placement
  obtain ⟨slot, index, rfl, nextRows⟩ := placement
  have zero : slot = 0#usize := UScalar.eq_of_val_eq (by simpa using index)
  subst slot
  have occupied : next.rows.val = [some (0#u64, value)] := nextRows
  obtain ⟨back, read, _⟩ := TableProofs.get_mut_spec next 0#usize
  exact ⟨next, back, inserted, by simpa [occupied, TableProofs.valueOf] using read⟩

end Http1AcceptanceFirstExchange
