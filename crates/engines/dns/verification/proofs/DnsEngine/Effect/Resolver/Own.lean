import DnsEngine.Effect.Resolver.Slots
import DnsEngine.Lemmas.Resolver.Shape
import DnsEngine.Record.Resolver.Memory

/-! # A resolver reads and writes the places of one row

With the shape, the places of each row are in the tables, so these reads and writes return. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P} {t : Tables} {slot : Usize} {row : lookup.LookupRow}

private theorem inside_places {rows width : Nat} (inside : slot.val < rows) :
    slot.val * width + width ≤ rows * width := by
  have := Nat.mul_le_mul_right width inside
  rwa [Nat.succ_mul] at this

theorem Shape.server_places (shape : Shape r t) (inside : slot.val < t.lookups.val.length) :
    slot.val * r.settings.servers.val + r.settings.servers.val ≤ t.servers.val.length :=
  shape.servers ▸ inside_places inside

theorem Shape.attempt_places (shape : Shape r t) (inside : slot.val < t.lookups.val.length) :
    slot.val * r.settings.work.val + r.settings.work.val ≤ t.attempts.val.length :=
  shape.attempts ▸ inside_places inside

/-- The first place of the row at `slot`. -/
theorem first_returns {α : Type} {s : Slice α} {width count : Usize}
    (room : slot.val * width.val + count.val ≤ s.val.length) :
    slot * width ⦃ first => first.val = slot.val * width.val ⦄ := by
  have := s.property
  exact Usize.mul_spec (by omega)

theorem servers_of_returns (tables : TablesOf mem r t) (shape : Shape r t)
    (at_ : t.lookups.val[slot.val]? = some row) :
    resolver.Resolver.servers_of mem r slot
      ⦃ servers => servers.val = t.serversOf r.settings slot row ⦄ := by
  have places := shape.server_places (List.getElem?_eq_some_iff.mp at_).1
  have few := (shape.rows slot row at_).servers
  have := t.servers.property
  simp only [resolver.Resolver.servers_of, tables.servers, tables.lookups, bind_ok,
    (slice_index_iff _ _ _).2 at_]
  step with first_returns (s := t.servers) (count := row.servers) as ⟨first, first_⟩
  step as ⟨last, last_⟩
  step as ⟨servers, servers_⟩
  simp [servers_, last_, first_, List.slice, Tables.serversOf]

theorem attempts_of_returns (tables : TablesOf mem r t) (shape : Shape r t)
    (at_ : t.lookups.val[slot.val]? = some row) :
    resolver.Resolver.attempts_of mem r slot
      ⦃ attempts => attempts.val = t.attemptsOf r.settings slot row ⦄ := by
  have places := shape.attempt_places (List.getElem?_eq_some_iff.mp at_).1
  have few := (shape.rows slot row at_).work
  have := t.attempts.property
  simp only [resolver.Resolver.attempts_of, tables.attempts, tables.lookups, bind_ok,
    (slice_index_iff _ _ _).2 at_]
  step with first_returns (s := t.attempts) (count := row.attempts) as ⟨first, first_⟩
  step as ⟨last, last_⟩
  step as ⟨attempts, attempts_⟩
  simp [attempts_, last_, first_, List.slice, Tables.attemptsOf]

end DnsResolver
