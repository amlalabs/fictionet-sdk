import DnsEngine.Effect.Lib.Search
import FictionetEngineDns

/-! # Looking for the row of a lookup -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

/-- `free_row` gives a free row, when there is one. -/
theorem free_row_ok {rows : Slice lookup.LookupRow} {found : Option Usize}
    (run : resolver.Resolver.free_row_loop rows 0#usize = ok found) :
    (∃ slot row, found = some slot ∧ rows.val[slot.val]? = some row ∧ row.state = .Free) ∨
      found = none ∧ ∀ row ∈ rows.val, row.state ≠ .Free := by
  refine first_row (rows := rows) (Fits := fun row : lookup.LookupRow => row.state = .Free)
    (fun i below r run => ?_)
    (fun i r past run => ?_) run <;>
    rw [resolver.Resolver.free_row_loop.eq_def] at run
  · simp only [show i < Slice.len rows by simpa using below, ↓reduceIte, bind_ok,
      index_eq rows i below] at run
    cases state : (rows.val[i.val]).state <;> simp only [state, bind_ok] at run
    case Free => exact .inl ⟨rfl, (ok_inj run).symm⟩
    all_goals exact .inr ⟨by simp, bind_ok_inv run⟩
  · simpa [past, eq_comm] using run

/-- `with_handle` finds a lookup that has the handle. -/
theorem with_handle_ok {rows : Slice lookup.LookupRow} {handle : U64} {found : Option Usize}
    (run : resolver.Resolver.with_handle_loop handle rows 0#usize = ok found) :
    (∃ slot row, found = some slot ∧ rows.val[slot.val]? = some row ∧
        row.state ≠ .Free ∧ row.handle = handle) ∨
      found = none ∧ ∀ row ∈ rows.val, ¬ (row.state ≠ .Free ∧ row.handle = handle) := by
  refine first_row (rows := rows)
    (Fits := fun row : lookup.LookupRow => row.state ≠ .Free ∧ row.handle = handle)
    (fun i below r run => ?_) (fun i r past run => ?_) run <;>
    rw [resolver.Resolver.with_handle_loop.eq_def] at run
  · simp only [show i < Slice.len rows by simpa using below, ↓reduceIte, bind_ok,
      index_eq rows i below] at run
    by_cases same : (rows.val[i.val]).handle = handle <;>
      cases state : (rows.val[i.val]).state <;> simp [state, same] at run ⊢ <;> first
      | exact run.symm
      | exact bind_ok_inv run
  · simpa [past, eq_comm] using run

end DnsResolver
