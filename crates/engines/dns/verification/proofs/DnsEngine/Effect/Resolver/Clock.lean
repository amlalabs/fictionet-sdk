import DnsEngine.Effect.Resolver.Build
import DnsEngine.Record.Resolver.Held

/-! # What a new reading of the clock does -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' : resolver.Resolver M L S T C R D P} {t t' : Tables}

/-- The loop over the lookups: each that is over at `at_` has ended. -/
private theorem ends_ok {at_ : U64} {rows after : Slice lookup.LookupRow}
    (run : resolver.Resolver.step_loop0 at_ rows 0#usize = ok after) :
    after.val.length = rows.val.length ∧ ∀ (j : Nat) new, after.val[j]? = some new →
      ∃ row, rows.val[j]? = some row ∧ ∃ over, lookup.over row at_ = ok over ∧
        new = match over with
          | none => row
          | some why => { row with state := .Ended why } := by
  refine each_changed (loop := resolver.Resolver.step_loop0 at_)
    (fun s i below after run => ?_) (fun s i after past run => ?_) run <;>
    rw [resolver.Resolver.step_loop0.eq_def] at run
  · simp only [show i < Slice.len s by simpa using below, ↓reduceIte, bind_ok,
      index_eq s i below] at run
    obtain ⟨over, asks, run⟩ := bind_ok_inv run
    cases over with
    | none =>
      obtain ⟨next, step, run⟩ := bind_ok_inv run
      exact ⟨s, _, next, (List.set_getElem_self below).symm, ⟨_, asks, rfl⟩, step, run⟩
    | some why =>
      obtain ⟨⟨row, puts⟩, place, run⟩ := bind_ok_inv run
      obtain ⟨next, step, run⟩ := bind_ok_inv run
      obtain ⟨here, writes⟩ := slice_index_mut_ok place
      obtain rfl := Option.some.inj ((List.getElem?_eq_getElem below).symm.trans here)
      exact ⟨_, _, next, writes _, ⟨_, asks, rfl⟩, step, run⟩
  · simpa [past, eq_comm] using run

/-- The loop over the connections: each one whose time to open is over is given up. -/
private theorem gives_up_ok {at_ : U64} {rows after : Slice connections.ConnectionRow}
    (run : resolver.Resolver.step_loop1 at_ rows 0#usize = ok after) :
    after.val.length = rows.val.length ∧ ∀ (j : Nat) new, after.val[j]? = some new →
      ∃ conn, rows.val[j]? = some conn ∧ Timed at_ conn new := by
  refine each_changed (loop := resolver.Resolver.step_loop1 at_)
    (fun s i below after run => ?_) (fun s i after past run => ?_) run <;>
    rw [resolver.Resolver.step_loop1.eq_def] at run
  · simp only [show i < Slice.len s by simpa using below, ↓reduceIte, bind_ok,
      index_eq s i below] at run
    cases link : (s.val[i.val]).link <;> simp only [link] at run
    case' Opening =>
      split at run <;> rename_i late
      · obtain ⟨⟨conn, puts⟩, place, run⟩ := bind_ok_inv run
        obtain ⟨next, step, run⟩ := bind_ok_inv run
        exact ⟨_, _, next, (slice_index_mut_ok place).2 _, .inr ⟨rfl, _, link, late⟩, step, run⟩
    all_goals
      obtain ⟨next, step, run⟩ := bind_ok_inv run
      refine ⟨s, _, next, (List.set_getElem_self below).symm, .inl ⟨rfl, ?_⟩, step, run⟩
      simp_all
  · simpa [past, eq_comm] using run

/-- `step`: a reading that is refused changes nothing. Else each lookup that is over then
has ended, and a connection whose time to open is over is given up. -/
theorem step_ok (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (tables' : TablesOf mem r' t') {now : fictionet_core.Time} {taken : Bool}
    (run : resolver.Resolver.step mem r now = ok (taken, r')) :
    (taken = false ∧ r' = r ∧ (now.val < r.opened.val + r.now.val ∨
      r.opened.val + 2 ^ 61 < now.val)) ∨ taken = true ∧ Keeps r r' t t' ∧ r'.draw = r.draw ∧
      r'.opened.val + r'.now.val = now.val ∧ r.now.val ≤ r'.now.val ∧
      Each r.settings t t' (Held.Aged r'.now) ∧
      List.Forall₂ (Timed r'.now) t.connections.val t'.connections.val := by
  simp only [resolver.Resolver.step] at run
  split at run <;> rename_i early
  · cases ok_inj run
    exact .inl ⟨rfl, rfl, .inl (Nat.lt_add_right _ (by simpa [UScalar.lt_equiv] using early))⟩
  obtain ⟨at_, minus, run⟩ := bind_ok_inv run
  have minus := sub_val minus
  simp only [limit_eq, bind_ok] at run
  split at run <;> rename_i late
  · cases ok_inj run
    refine .inl ⟨rfl, rfl, ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, UScalar.lt_equiv] at late
    simp at late
    omega
  obtain ⟨⟨rows, back⟩, takes, run⟩ := bind_ok_inv run
  obtain ⟨rows', ends, run⟩ := bind_ok_inv run
  obtain ⟨⟨conns, back'⟩, takes', run⟩ := bind_ok_inv run
  obtain ⟨conns', gives, run⟩ := bind_ok_inv run
  cases ok_inj run
  obtain ⟨rfl, stored⟩ := viewed lawful.lookups tables.lookups takes
  obtain ⟨rfl, stored'⟩ := viewed lawful.connections tables.connections takes'
  obtain ⟨same, ends⟩ := ends_ok ends
  obtain ⟨same', gives⟩ := gives_up_ok gives
  obtain rfl : t' = { t with lookups := rows', connections := conns' } := tables'.unique {
    tables with lookups := stored rows' same, connections := stored' conns' same' }
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, UScalar.lt_equiv] at late
  refine .inr ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, by simp; omega, by simp; omega, fun slot => ?_, ?_⟩
  · simp only [Tables.held]
    cases was : t.lookups.val[slot.val]? with
    | none =>
      have := List.getElem?_eq_none_iff.1 was
      simp [show rows'.val[slot.val]? = none from List.getElem?_eq_none (by omega)]
    | some row =>
      have inside := (List.getElem?_eq_some_iff.mp was).1
      have now_ := List.getElem?_eq_getElem (same ▸ inside)
      obtain ⟨_, was', over, asks, is_⟩ := ends _ _ now_
      obtain rfl := Option.some.inj (was.symm.trans was')
      refine ⟨_, by rw [now_]; rfl, over, asks, ?_⟩
      rw [is_]; cases over <;> rfl
  · refine List.forall₂_iff_get.2 ⟨same'.symm, fun j below below' => ?_⟩
    obtain ⟨_, was, timed⟩ := gives j _ (List.getElem?_eq_getElem below')
    cases Option.some.inj ((List.getElem?_eq_getElem below).symm.trans was)
    exact timed

end DnsResolver
