import DnsEngine.Effect.Resolver.Changes
import DnsEngine.Effect.Lib.Search

/-! # The end of a lookup that is over -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r' : resolver.Resolver M L S T C R D P} {t : Tables}

/-- What `next_end` makes of a lookup: why it has ended, if it is over. -/
private def Over (now : U64) (row : lookup.LookupRow) : Option Failure → Prop
  | some why => row.state = .Ended why ∨
      row.state = .Live ∧ lookup.over row now = ok (some why)
  | none => row.state = .Free ∨ row.state = .Live ∧ lookup.over row now = ok none

/-- The loop of `next_end` from place `i` on, in a resolver with the tables `t`. -/
private theorem next_end_loop_ok {r : resolver.Resolver M L S T C R D P}
    (lawful : MemoryLawful mem) (tables : TablesOf mem r t) {out : Option Output} (i : Usize)
    (run : resolver.Resolver.next_end_loop mem r i = ok (out, r'.opened, r'.now, r'.draw, r'.oldest,
      r'.settings, r'.lookups, r'.servers, r'.attempts, r'.connections, r'.round_trips,
      r'.addresses, r'.ports)) :
    (∃ slot row why t', Over r.now row (some why) ∧ out = some (.Failed row.handle why) ∧
      Changes mem r r' t t' slot row { row with state := .Free } ∧ t'.servers = t.servers ∧
      t'.attempts = t.attempts) ∨
    out = none ∧ TablesOf mem r' t ∧ r' = { r with lookups := r'.lookups } ∧
      ∀ (j : Nat) row, i.val ≤ j → t.lookups.val[j]? = some row → Over r.now row none := by
  rw [resolver.Resolver.next_end_loop.eq_def] at run
  simp only [tables.lookups, bind_ok] at run
  by_cases below : i.val < t.lookups.val.length
  · simp only [show i < Slice.len t.lookups by simpa using below, ↓reduceIte] at run
    obtain ⟨⟨_, back⟩, takes, run⟩ := bind_ok_inv run
    obtain ⟨⟨row, puts⟩, place, run⟩ := bind_ok_inv run
    obtain ⟨⟨state, ended⟩, ends, run⟩ := bind_ok_inv run
    obtain ⟨at_, writes⟩ := row_put lawful.lookups tables.lookups takes place
    obtain ⟨over, same⟩ : Over r.now row ended ∧ state = row.state := by
      cases is_ : row.state <;> rw [is_] at ends
      case Live =>
        obtain ⟨ended, asks, ends⟩ := bind_ok_inv ends
        cases ok_inj ends
        cases ended <;> simp [Over, is_, asks]
      all_goals cases ok_inj ends; simp [Over, is_]
    subst same
    cases ended with
    | some why =>
      obtain ⟨⟩ := r'
      cases ok_inj run
      exact .inl ⟨i, row, why, _, over, rfl, changes_row lawful tables takes place rfl, rfl, rfl⟩
    | none =>
      obtain ⟨next, step, run⟩ := bind_ok_inv run
      have step : next.val = i.val + 1 := by simpa using add_val step
      have back_ : puts row = t.lookups := Slice.ext _ _ (by
        obtain ⟨_, is_⟩ := List.getElem?_eq_some_iff.1 at_
        rw [(writes row).2, ← is_, List.set_getElem_self])
      have stored := (writes row).1
      rw [back_] at stored
      rcases next_end_loop_ok (r := { r with lookups := back (puts row) }) lawful
        { tables with lookups := back_ ▸ stored } next run with
        ⟨slot, row, why, t', over, is_, c, same⟩ | ⟨rfl, tables', is_, all⟩
      · exact .inl ⟨slot, row, why, t', over, is_, { c with rest := c.rest }, same⟩
      · refine .inr ⟨rfl, tables', is_, fun j row' low there => ?_⟩
        rcases Nat.eq_or_lt_of_le low with rfl | low
        · exact Option.some.inj (at_.symm.trans there) ▸ over
        · exact all j row' (by omega) there
  · simp only [show ¬ i < Slice.len t.lookups by simpa using below, ↓reduceIte] at run
    obtain ⟨⟩ := r'
    cases ok_inj run
    refine .inr ⟨rfl, tables, rfl, fun j row low there => ?_⟩
    have := (List.getElem?_eq_some_iff.mp there).1
    omega
termination_by t.lookups.val.length - i.val
decreasing_by omega

/-- `next_end`: the first lookup that is over makes its row free. When none is, the tables
are as they were. -/
theorem next_end_ok {r : resolver.Resolver M L S T C R D P} (lawful : MemoryLawful mem)
    (tables : TablesOf mem r t) {out : Option Output}
    (run : resolver.Resolver.next_end mem r = ok (out, r')) :
    (∃ slot row why t', (row.state = .Ended why ∨
        row.state = .Live ∧ lookup.over row r.now = ok (some why)) ∧
      out = some (.Failed row.handle why) ∧
      Changes mem r r' t t' slot row { row with state := .Free } ∧ t'.servers = t.servers ∧
      t'.attempts = t.attempts) ∨
    out = none ∧ TablesOf mem r' t ∧ r' = { r with lookups := r'.lookups } ∧
      ∀ row ∈ t.lookups.val,
        row.state = .Free ∨ row.state = .Live ∧ lookup.over row r.now = ok none := by
  obtain ⟨_, loops, run⟩ := bind_ok_inv run
  cases ok_inj run
  refine (next_end_loop_ok lawful tables _ loops).imp_right
    fun ⟨none_, tables', is_, all⟩ => ⟨none_, tables', is_, fun row member => ?_⟩
  obtain ⟨j, at_⟩ := List.mem_iff_getElem?.1 member
  exact all j row (by simp) at_

end DnsResolver
