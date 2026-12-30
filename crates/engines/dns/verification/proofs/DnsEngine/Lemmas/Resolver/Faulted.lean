import DnsEngine.Lemmas.Resolver.Again

/-! # A server is removed for a lookup, and the shape stays -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P} {t : Tables} {slot : Usize} {row : lookup.LookupRow}

/-- Without the server at place `k`, which has been removed, the shape is the same. -/
private theorem removed_shape (shape : Shape r t)
    (at_ : t.lookups.val[slot.val]? = some row) {k at_k : Usize} (known : k.val < row.servers.val)
    (sum : at_k.val = slot.val * r.settings.servers.val + k.val) {s : lookup.ServerRow}
    (there : t.servers.val[at_k.val]? = some s) :
    Shape r { t with servers := t.servers.set at_k { s with removed := true } } := by
  have fits := shape.rows slot row at_
  have few := fits.servers
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.1 at_
  refine shape.row (List.set_getElem_self inside).symm
    ⟨by simp, fun j out => by rw [Slice.set_val_eq, List.getElem?_set_ne (by omega)]⟩ .refl rfl
    { fits with apart := ?_ }
  have own : (t.serversOf r.settings slot t.lookups.val[slot.val])[k.val]? = some s := by
    rw [Tables.serversOf, List.getElem?_take_of_lt known, List.getElem?_drop, ← sum, there]
  rw [Tables.serversOf, Slice.set_val_eq, sum, ← List.set_drop, List.take_set]
  exact endpoints_set (now := { s with removed := true }) own rfl ▸ fits.apart

theorem fault_shape (lawful : MemoryLawful mem) (tables : TablesOf mem r t) (shape : Shape r t)
    (at_ : t.lookups.val[slot.val]? = some row) (live : row.state ≠ .Free) {place : Usize}
    {a : lookup.Attempt}
    (asked : (t.attemptsOf r.settings slot row)[place.val]? = some a) :
    resolver.Resolver.server_fault mem r slot place ⦃ _ r' => Shaped mem r' ⦄ := by
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  have fits := shape.rows slot row at_
  have places := shape.server_places inside
  have places' := shape.attempt_places inside
  have most := t.servers.property
  have most' := t.attempts.property
  have few := fits.servers
  have work := fits.work
  have known := (fits.attempts a (List.mem_of_getElem? asked)).1
  have flies : place.val < row.attempts.val := by
    have := (List.getElem?_eq_some_iff.mp asked).1
    simp only [Tables.attemptsOf, List.length_take] at this
    omega
  unfold resolver.Resolver.server_fault
  step with attempts_of_returns tables shape at_ as ⟨attempts, attempts_⟩
  rw [(slice_index_iff _ _ _).2 (attempts_ ▸ asked), bind_ok]
  step with first_returns (s := t.servers) (count := r.settings.servers) places as ⟨first, first_⟩
  step with first_returns (s := t.attempts) (count := r.settings.work) places' as ⟨work₀, work₀_⟩
  step with view_returns lawful.servers tables.servers as ⟨view, back, view_, stored⟩
  subst view_
  step as ⟨at_k, at_k_⟩
  step as ⟨s, puts, s_, puts_⟩
  subst puts_
  have shape₁ := (removed_shape shape at_ known (first_ ▸ at_k_)
    (s_ ▸ List.getElem?_eq_getElem (by omega))).of_same (r' := { r with
      servers := back (t.servers.set at_k { s with removed := true }) }) rfl
  have tables₁ : TablesOf mem { r with
      servers := back (t.servers.set at_k { s with removed := true }) }
      { t with servers := t.servers.set at_k { s with removed := true } } :=
    { tables with servers := stored _ (by simp) }
  step with servers_of_returns tables₁ shape₁ at_ as ⟨servers, servers_⟩
  step with one_left_returns as ⟨more⟩
  split
  swap
  · exact end_shape lawful tables₁ shape₁ at_ live _
  obtain ⟨_, back₁, puts₁, takes, there⟩ := row_open lawful tables₁ at_
  refine after_run takes (after_run there ?_)
  step as ⟨after, after_⟩
  refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> simp) fun next _ => ?_
  obtain ⟨⟨_, back₂⟩, takes₂, rfl, -⟩ := ok_of_spec
    (view_returns lawful.attempts tables.attempts)
  obtain ⟨last, sum, last_⟩ := ok_of_spec
    (Usize.add_spec (x := work₀) (y := r.settings.work) (by omega))
  obtain ⟨⟨own, puts₂⟩, part⟩ := part_returns (s := t.attempts) last_ (by omega)
  obtain ⟨own_, writes⟩ := range_put lawful.attempts tables.attempts takes₂ sum part
  rw [work₀_] at own_ writes
  have long : own.val.length = r.settings.work.val := by rw [own_]; simp; omega
  refine after_run takes₂ (after_run sum (after_run part ?_))
  step with leave_returns (row := { row with next, preferred := none }) (own := own)
    (gone := place) (by simp only [Slice.length]; omega) flies
    as ⟨row', own', same, left, less, row'_, stay⟩
  subst row'_
  obtain ⟨stored₂, inside₂, outside⟩ := writes own' same
  have c := changes_row (after := { row with next, preferred := none, attempts := left }) lawful
    tables₁ takes there rfl
  have own_only : OnlyOwn slot.val r.settings.work.val t.attempts.val (puts₂ own').val :=
    .of_part le_rfl (by rw [inside₂]; exact same.trans long) outside places'
  have shape₂ := shape₁.row (t' := { t with
    lookups := puts₁ { row with next, preferred := none, attempts := left }
    servers := t.servers.set at_k { s with removed := true }, attempts := puts₂ own' })
    c.lookups .refl own_only rfl {
      shape₁.rows slot row at_ with
      work := by simp only at less ⊢; omega
      preferred := by simp
      attempts := fun b flies => fits.attempts b (by
        have := stay b (by rwa [← inside₂, List.take_take, min_eq_left (by omega)])
        rwa [own_, List.take_take, min_eq_left (by omega)] at this) }
  refine WP.spec_bind (spend_shape lawful ?_ (shape₂.of_same rfl)
    (by simpa [Slice.length, c.lookups] using inside)) fun r' ⟨t', tables', shape', _⟩ => ?_
  · exact { c.tables with attempts := stored₂ }
  · exact (WP.spec_ok _).2 ⟨t', tables', shape'⟩

end DnsResolver
