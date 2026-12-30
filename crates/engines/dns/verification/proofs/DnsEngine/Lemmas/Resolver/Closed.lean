import DnsEngine.Effect.Lib.Returns
import DnsEngine.Effect.Resolver.Scans

/-! # A closed connection leaves the shape

Every row forgets its queries on the connection, a free one too. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

private theorem forget_loop_returns {P : lookup.Attempt → Prop} (own : Slice lookup.Attempt)
    (key : U64) (count kept : Usize) (lost : Bool) (i : Usize) (few : count.val ≤ own.length)
    (low : kept.val ≤ i.val) (front : ∀ a ∈ own.val.take kept.val, P a)
    (rest : ∀ (j : Nat) a, i.val ≤ j → j < count.val → own.val[j]? = some a → P a) :
    lookup.forget_loop own key count kept lost i ⦃ after kept' _ => after.length = own.length ∧
      kept'.val ≤ max kept.val count.val ∧ ∀ a ∈ after.val.take kept'.val, P a ⦄ := by
  unfold lookup.forget_loop
  simp only [route_is_tcp_eq, bind_ok]
  split
  · step as ⟨attempt, attempt_⟩
    have here : P attempt :=
      rest i attempt le_rfl (by scalar_tac) (attempt_ ▸ List.getElem?_eq_getElem (by scalar_tac))
    split
    · step as ⟨next, next_⟩
      step with forget_loop_returns own key count kept _ next few (by omega) front
        (fun j a from_ => rest j a (by omega)) as ⟨after, kept', lost', long, most, all⟩
      exact ⟨long, most, all⟩
    · step as ⟨moved, moved_⟩
      step as ⟨kept₁, kept₁_⟩
      step as ⟨next, next_⟩
      have front' : ∀ a ∈ moved.val.take kept₁.val, P a := fun a from_ => by
        rw [kept₁_, moved_, Slice.set_val_eq, List.take_add_one, List.take_set_of_le le_rfl,
          List.getElem?_set_self (by scalar_tac), List.mem_append] at from_
        rcases from_ with old | new
        · exact front a old
        · obtain rfl : a = attempt := by simpa using new
          exact here
      have rest' (j : Nat) (a : lookup.Attempt) (from_ : next.val ≤ j) (below : j < count.val)
          (at_ : moved.val[j]? = some a) : P a := by
        rw [moved_, Slice.set_val_eq, List.getElem?_set_ne (by omega)] at at_
        exact rest j a (by omega) below at_
      step with forget_loop_returns moved key count kept₁ _ next (by simpa [moved_] using few)
        (by omega) front' rest' as ⟨after, kept', lost', long, most, all⟩
      exact ⟨by simpa [moved_] using long, by scalar_tac, all⟩
  · exact (WP.spec_ok _).2 ⟨rfl, by omega, front⟩
termination_by count.val - i.val
decreasing_by all_goals scalar_decr_tac

/-- `forget`: the queries that are left are among those that were there. -/
theorem forget_returns {P : lookup.Attempt → Prop} {row : lookup.LookupRow}
    {own : Slice lookup.Attempt} (key now : U64) (few : row.attempts.val ≤ own.length)
    (all : ∀ a ∈ own.val.take row.attempts.val, P a) :
    lookup.forget row own key now ⦃ row' own' => own'.length = own.length ∧
      ∃ kept next, kept.val ≤ row.attempts.val ∧
        row' = { row with attempts := kept, next := next } ∧
        ∀ a ∈ own'.val.take kept.val, P a ⦄ := by
  unfold lookup.forget
  step with forget_loop_returns own key row.attempts 0#usize false 0#usize few le_rfl (by simp)
    (fun j a _ low at_ => all a (List.mem_of_getElem? (by
      rwa [List.getElem?_take_of_lt low])))
    as ⟨after, kept, lost, long, most, left⟩
  have most : kept.val ≤ row.attempts.val := by simpa using most
  split <;> simp only [WP.spec_ok, WP.uncurry'_pair] <;>
    exact ⟨long, kept, _, most, rfl, left⟩

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P} {t : Tables}

private theorem closed_loop_returns (lawful : MemoryLawful mem) {held : T}
    {attempts : Slice lookup.Attempt} {rows : Slice lookup.LookupRow} (key : U64) (slot : Usize)
    (is_ : mem.coreconvertAsRefSelf_AttemptsSliceAttemptInst.as_ref held = ok attempts)
    (shape : Shape r { t with lookups := rows, attempts }) :
    resolver.Resolver.closed_loop mem r.now r.settings held key rows slot
      ⦃ set held' rows' => set = r.settings ∧ rows'.length = rows.length ∧ ∃ attempts',
        mem.coreconvertAsRefSelf_AttemptsSliceAttemptInst.as_ref held' = ok attempts' ∧
        Shape r { t with lookups := rows', attempts := attempts' } ⦄ := by
  unfold resolver.Resolver.closed_loop
  dsimp only
  split
  swap
  · exact (WP.spec_ok _).2 ⟨rfl, rfl, attempts, is_, shape⟩
  next below =>
  have inside : slot.val < rows.length := by scalar_tac
  have places := shape.attempt_places inside
  have at_ := List.getElem?_eq_getElem (l := rows.val) inside
  have fits := shape.rows slot _ at_
  have work := fits.work
  simp only at places
  have most := attempts.property
  step with first_returns (s := attempts) (count := r.settings.work) places as ⟨first, first_⟩
  obtain ⟨⟨view, back⟩, takes, view_, -⟩ := ok_of_spec (view_returns lawful.attempts is_)
  obtain rfl : attempts = view := view_.symm
  obtain ⟨last, sum, last_⟩ := ok_of_spec
    (Usize.add_spec (x := first) (y := r.settings.work) (by omega))
  obtain ⟨⟨own, puts⟩, part⟩ := part_returns (s := attempts) last_ (by omega)
  obtain ⟨own_, writes⟩ := range_put lawful.attempts is_ takes sum part
  obtain ⟨⟨row, puts'⟩, place, rfl, -⟩ :=
    ok_of_spec (Slice.index_mut_usize_spec rows slot inside)
  obtain ⟨-, writes'⟩ := slice_index_mut_ok place
  have long : own.val.length = r.settings.work.val := by rw [own_]; simp; omega
  obtain ⟨⟨row', own'⟩, forgets, long', kept, next, less, rfl, left⟩ := ok_of_spec
    (forget_returns (row := rows.val[slot.val]) (own := own) key r.now
      (by rw [Slice.length, long]; omega)
      (fun a flies => fits.attempts a (by
        rw [own_, first_, List.take_take, min_eq_left (by omega)] at flies; exact flies)))
  refine after_run takes (after_run sum (after_run part (after_run place (after_run forgets ?_))))
  obtain ⟨stored, inside', outside⟩ := writes own' long'
  rw [first_] at inside' outside
  have shape' := shape.row
    (t' := { t with
      lookups := puts' { rows.val[slot.val] with attempts := kept, next := next }
      attempts := puts own' })
    (writes' _) .refl
    (.of_part le_rfl (by rw [inside']; exact long'.trans long) outside places) rfl {
      fits with
      work := by simp only; omega
      attempts := fun a flies => left a (by
        rw [← inside', List.take_take, min_eq_left (by omega)]; exact flies) }
  step as ⟨after, after_⟩
  step with closed_loop_returns lawful key after stored shape'
    as ⟨set, held', rows', same, size, attempts', held_, shape₁⟩
  exact ⟨same, size.trans (by rw [Slice.length, writes', List.length_set]), attempts', held_,
    shape₁⟩
termination_by rows.length - slot.val
decreasing_by rw [Slice.length, writes', List.length_set]; scalar_tac

/-- `closed` returns, and the shape stays. -/
theorem closed_returns (lawful : MemoryLawful mem) (shaped : Shaped mem r) (key : U64)
    (after : connections.Link) :
    resolver.Resolver.closed mem r key after ⦃ _ r' => Shaped mem r' ⦄ := by
  obtain ⟨t, tables, shape⟩ := shaped
  unfold resolver.Resolver.closed connections.ConnectionRow.open
  simp only [tables.connections, bind_ok]
  step as ⟨found, found_⟩
  cases found with
  | none => exact (WP.spec_ok _).2 ⟨t, tables, shape⟩
  | some place =>
    have inside := found_ place rfl
    step as ⟨link, link_⟩
    cases link.link <;>
      simp only [bind_ok, Option.isNone_none, Option.isNone_some, Bool.false_eq_true,
        ↓reduceIte] <;>
      try exact (WP.spec_ok _).2 ⟨t, tables, shape⟩
    step with view_returns lawful.connections tables.connections as ⟨view, back, view_, stored⟩
    subst view_
    step as ⟨row, puts, row_, puts_⟩
    step with view_returns lawful.lookups tables.lookups as ⟨view, back', view_, stored'⟩
    subst view_
    step with closed_loop_returns (t := t) lawful key 0#usize tables.attempts shape
      as ⟨set, held, rows, same, size, attempts, held_, shape'⟩
    exact ⟨{ t with lookups := rows, attempts, connections := puts _ },
      { tables with
        lookups := stored' _ size, attempts := held_
        connections := stored _ (by simp [puts_]) },
      Shape.of_same { shape' with } (by rw [same])⟩

end DnsResolver
