import DnsEngine.Lemmas.Resolver.Acts
import DnsEngine.Lemmas.Resolver.Stepped

/-! # `give` returns, and the shape stays -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P} {t : Tables}

/-- From place `i` on, a lookup that is due has work left. -/
private def Left (now : U64) (t : Tables) (i : Nat) : Prop :=
  ∀ (slot : Nat) row, i ≤ slot → t.lookups.val[slot]? = some row → row.state = .Live →
    row.next.val ≤ now.val → 0 < row.remaining.val

private theorem next_end_loop_shape {r : resolver.Resolver M L S T C R D P} {t : Tables}
    (lawful : MemoryLawful mem) (tables : TablesOf mem r t) (shape : Shape r t) (i : Usize)
    (before : ∀ (slot : Nat) row, slot < i.val → t.lookups.val[slot]? = some row →
      row.state = .Live → row.next.val ≤ r.now.val → 0 < row.remaining.val) :
    resolver.Resolver.next_end_loop mem r i
      ⦃ out opened now draw oldest settings l s a c m d p => ∃ t',
        let r' : resolver.Resolver M L S T C R D P := ⟨opened, now, draw, oldest, settings,
          l, s, a, c, m, d, p⟩
        TablesOf mem r' t' ∧ Shape r' t' ∧ (out = none → Left now t' 0) ⦄ := by
  unfold resolver.Resolver.next_end_loop
  simp only [tables.lookups, bind_ok]
  split
  · next below =>
    have inside : i.val < t.lookups.val.length := by simpa using below
    obtain ⟨row, at_⟩ : ∃ row, t.lookups.val[i.val]? = some row :=
      ⟨_, List.getElem?_eq_getElem inside⟩
    have fits := shape.rows i _ at_
    obtain ⟨_, back, puts, takes, place⟩ := row_open lawful tables at_
    have ended : (match row.state with
        | .Free => ok (.Free, none)
        | .Live => do
          let ended ← lookup.over row r.now
          ok (.Live, ended)
        | .Ended why => ok (row.state, some why) : Result (lookup.State × Option Failure))
        ⦃ state ended => state = row.state ∧ (ended = none → row.state = .Live →
          row.next.val ≤ r.now.val → 0 < row.remaining.val) ⦄ := by
      cases state : row.state with
      | Live =>
        step with over_returns row r.now as ⟨why, _, due⟩
        exact fun none_ => due none_ state
      | _ => simp
    refine after_run takes (after_run place (WP.spec_bind ended ?_))
    rintro ⟨state, ended⟩ ⟨rfl, due⟩
    cases ended with
    | none =>
      have changes := changes_row (after := row) lawful tables takes place rfl
      have same : (puts row).length = t.lookups.length := by
        simpa using congrArg List.length changes.lookups
      step as ⟨next, next_⟩
      refine next_end_loop_shape lawful changes.tables (changes.shape shape rfl rfl fits) next
        fun slot row' low there => ?_
      rw [changes.lookups, List.getElem?_set] at there
      split at there
      · obtain ⟨-, rfl⟩ := by simpa using there
        exact due rfl
      · exact before slot row' (by omega) there
    | some why =>
      have changes := changes_row (after := { row with state := .Free }) lawful tables takes place
        rfl
      exact (WP.spec_ok _).2 ⟨_, changes.tables,
        changes.shape shape rfl rfl { fits with asks := by simp, named := by simp },
        fun none_ => by cases none_⟩
  · next past =>
    exact (WP.spec_ok _).2 ⟨t, tables, shape, fun _ slot row _ at_ => before slot row (by
      have := (List.getElem?_eq_some_iff.mp at_).1
      simp at past; omega) at_⟩
termination_by t.lookups.length - i.val
decreasing_by all_goals scalar_decr_tac

private theorem next_close_loop_shape (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (shape : Shape r t) (i : Usize) :
    resolver.Resolver.next_close_loop mem r i
      ⦃ _ opened now draw oldest settings l s a c m d p => Shaped mem
        (⟨opened, now, draw, oldest, settings, l, s, a, c, m, d, p⟩ :
          resolver.Resolver M L S T C R D P) ⦄ := by
  unfold resolver.Resolver.next_close_loop
  simp only [tables.connections, bind_ok]
  split
  · step as ⟨row, row_⟩
    have closes : (match row.link with
        | .Free => ok none
        | .Opening _ => ok none
        | .Open key => do
          let b ← resolver.Resolver.serves mem r key row.remote
          if b then ok none else ok (some key)
        | .Closing key => ok (some key) : Result (Option U64)) ⦃ _ => True ⦄ := by
      cases row.link <;> simp only [WP.spec_ok]
      step with serves_returns tables shape as ⟨b⟩
      split <;> simp
    refine WP.spec_bind closes fun close _ => ?_
    cases close with
    | none =>
      step as ⟨next, next_⟩
      exact next_close_loop_shape lawful tables shape next
    | some key =>
      step with view_returns lawful.connections tables.connections as ⟨view, back, view_, stored⟩
      subst view_
      step as ⟨row, puts, row_, puts_⟩
      exact ⟨{ t with connections := puts _ },
        { tables with connections := stored _ (by simp [puts_]) }, { shape with }⟩
  · exact (WP.spec_ok _).2 ⟨t, tables, shape⟩
termination_by t.connections.length - i.val
decreasing_by all_goals scalar_decr_tac

private theorem give_loop_shape {r : resolver.Resolver M L S T C R D P} {t : Tables}
    (lawful : MemoryLawful mem) (tables : TablesOf mem r t) (shape : Shape r t)
    (i : Usize) (left : Left r.now t i.val) :
    resolver.Resolver.give_loop mem r i ⦃ _ r' => Shaped mem r' ⦄ := by
  unfold resolver.Resolver.give_loop
  simp only [tables.lookups, bind_ok]
  split
  · next below =>
    step as ⟨row, row_⟩
    have at_ := at_row below row_
    have on (t' : Tables) (after : i.val < t'.lookups.length)
        (same : ∀ j, i.val < j → t'.lookups.val[j]? = t.lookups.val[j]?) (next : Usize)
        (next_ : next.val = i.val + 1) : Left r.now t' next.val :=
      fun slot row low at_ => left slot row (by omega) (same slot (by omega) ▸ at_)
    refine WP.spec_bind (Pₘ := fun b => b = true → row.state = .Live)
      (by cases row.state <;> simp) fun live live_ => ?_
    split
    · next due =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at due
      step with act_shape lawful tables shape at_ (left i row le_rfl at_ (live_ due.1) due.2)
        as ⟨out, r', acted⟩
      obtain ⟨t', tables', shape', none_⟩ := acted
      cases out with
      | some out => exact (WP.spec_ok _).2 ⟨t', tables', shape'⟩
      | none =>
        obtain ⟨now, after, set⟩ := none_ rfl
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        step as ⟨next, next_⟩
        exact give_loop_shape lawful tables' shape' next (now ▸ on t' (by
          simpa [Slice.length, set] using below) (fun j high => by
            rw [set, List.getElem?_set_ne (by omega)]) next next_)
    · step as ⟨next, next_⟩
      exact give_loop_shape lawful tables shape next (on t (by simpa using below)
        (fun _ _ => rfl) next next_)
  · unfold resolver.Resolver.next_close
    refine WP.spec_bind (next_close_loop_shape lawful tables shape 0#usize) ?_
    rintro ⟨⟩ shaped
    exact (WP.spec_ok _).2 shaped
termination_by t.lookups.length - i.val
decreasing_by all_goals scalar_decr_tac

private theorem next_end_shape (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (shape : Shape r t) : resolver.Resolver.next_end mem r ⦃ out r' => ∃ t',
      TablesOf mem r' t' ∧ Shape r' t' ∧ (out = none → Left r'.now t' 0) ⦄ := by
  unfold resolver.Resolver.next_end
  refine WP.spec_bind (next_end_loop_shape lawful tables shape 0#usize
    fun _ _ low => absurd low (by simp)) ?_
  rintro ⟨⟩ found
  exact (WP.spec_ok _).2 found

theorem give_shape (lawful : MemoryLawful mem) (shaped : Shaped mem r) :
    resolver.Resolver.give mem r ⦃ _ r' => Shaped mem r' ⦄ := by
  obtain ⟨t, tables, shape⟩ := shaped
  unfold resolver.Resolver.give
  step with next_end_shape lawful tables shape as ⟨out, r', t', tables', shape', left⟩
  cases out with
  | some out => exact (WP.spec_ok _).2 ⟨t', tables', shape'⟩
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact give_loop_shape lawful tables' shape' 0#usize (left rfl)

end DnsResolver
