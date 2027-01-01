import DnsEngine.Effect.Resolver.Build
import DnsEngine.Effect.Resolver.Fill
import DnsEngine.Record.Resolver.Held
import Millis

/-! # What a new resolver holds -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib
open DnsResponderArena (Lawful)

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P}

/-- What is written to a table, with its length, is what it holds then. -/
private theorem stored {A Row : Type} {ref : core.convert.AsRef A (Slice Row)}
    {put : core.convert.AsMut A (Slice Row)} (lawful : Lawful ref put) {x : A}
    {view new : Slice Row} {back : Slice Row → A} (takes : put.as_mut x = ok (view, back))
    (same : new.val.length = view.val.length) : ref.as_ref (back new) = ok new := by
  obtain ⟨_, _, law⟩ := lawful x
  exact (viewed lawful law.as_ref takes).2 new same

/-- A new resolver has the places its builder asks for, and holds no lookup, no connection and no
draw. -/
theorem built_ok {A : Type} (lawful : MemoryLawful mem) {b : builder.Builder A}
    {now : fictionet_core.Time} {arenas : resolver.Arenas M L S T C R D P}
    (run : builder.Builder.build_in mem b now arenas = ok (.Ok r)) :
    r.opened.val = now.micros.val / 1000 ∧ r.now = 0#u64 ∧ r.draw = none ∧ ∃ t, TablesOf mem r t ∧
      t.lookups.len = b.limits.lookups ∧ t.addresses = b.addresses ∧ t.ports = b.excluded_ports ∧
      (∀ conn ∈ t.connections.val, conn.link = .Free) ∧
      (∀ rows, mem.coreconvertAsRefSelf_ConnectionsSliceConnectionRowInst.as_ref
        arenas.connections = ok rows → t.connections.val.length = rows.val.length) ∧
      ∀ slot x, t.held r.settings slot = some x → x.row.state = .Free := by
  obtain ⟨_, -, sized, -, ⟨⟨_, brought, many⟩, -⟩, new⟩ := build_in_ok run
  obtain ⟨⟨_, back⟩, takes, new⟩ := bind_ok_inv new
  obtain ⟨rows, fills, new⟩ := bind_ok_inv new
  obtain ⟨⟨_, back₁⟩, takes₁, new⟩ := bind_ok_inv new
  obtain ⟨conns, fills₁, new⟩ := bind_ok_inv new
  obtain ⟨⟨_, back₂⟩, takes₂, new⟩ := bind_ok_inv new
  obtain ⟨trips, fills₂, new⟩ := bind_ok_inv new
  obtain ⟨⟨_, back₃⟩, takes₃, new⟩ := bind_ok_inv new
  obtain ⟨own, copies, new⟩ := bind_ok_inv new
  obtain ⟨⟨_, back₄⟩, takes₄, new⟩ := bind_ok_inv new
  obtain ⟨ports, copies₁, new⟩ := bind_ok_inv new
  obtain ⟨ms, reads, opened⟩ := Machines.as_millis_spec now
  rw [reads, bind_ok] at new
  cases ok_inj new
  have rows_ := fill_ok fills
  have conns_ := fill_ok fills₁
  obtain ⟨rfl, same₃⟩ := copy_ok copies
  obtain ⟨rfl, same₄⟩ := copy_ok copies₁
  obtain ⟨servers, _, servers_⟩ := lawful.servers arenas.servers
  obtain ⟨attempts, _, attempts_⟩ := lawful.attempts arenas.attempts
  refine ⟨opened, rfl, rfl, ⟨rows, servers, attempts, conns, trips, _, _⟩, {
    lookups := stored lawful.lookups takes (by simp [rows_])
    servers := servers_.as_ref
    attempts := attempts_.as_ref
    connections := stored lawful.connections takes₁ (by simp [conns_])
    roundTrips := stored lawful.roundTrips takes₂ (by simp [fill_ok fills₂])
    addresses := stored lawful.addresses takes₃ same₃
    ports := stored lawful.ports takes₄ same₄ }, ?_, rfl, rfl, ?_, fun rows brought => ?_, ?_⟩
  · obtain ⟨rfl, -⟩ := viewed lawful.lookups brought takes
    exact sized.lookups ▸ many ▸ UScalar.eq_of_val_eq (by simp [rows_])
  · intro conn member
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 (conns_ ▸ member)
    simp [connections.ConnectionRow.EMPTY]
  · obtain ⟨rfl, -⟩ := viewed lawful.connections brought takes₁
    simp [conns_]
  · intro slot x held
    obtain ⟨row, at_, rfl⟩ := Option.map_eq_some_iff.1 held
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 (rows_ ▸ List.mem_of_getElem? at_)
    simp [lookup.LookupRow.EMPTY]

end DnsResolver
