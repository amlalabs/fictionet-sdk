import DnsEngine.Effect.Lib.Returns
import DnsEngine.Effect.Resolver.Own
import DnsEngine.Top.Resolver.Servers
import Millis

/-! # `begin` returns -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P} {t : Tables}

@[local step]
private theorem local_returns (addresses : Slice fictionet_core.addresses.Address)
    (server : Server) : resolver.local_for addresses server ⦃ _ => True ⦄ := by
  obtain ⟨_, run, -⟩ := local_rfc addresses server
  simp [run]

@[local step]
private theorem longest_returns (set : resolver.Settings) :
    resolver.Settings.lookup_most_ms set ⦃ _ => True ⦄ := by
  unfold resolver.Settings.lookup_most_ms
  dsimp only [lift, bind_ok]
  split <;> simp only [bind_ok] <;> split <;> simp

private theorem begin_loop_returns (lawful : MemoryLawful mem) {table : S} {held : D}
    {addresses : Slice fictionet_core.addresses.Address} {rows : Slice lookup.ServerRow}
    (own : mem.coreconvertAsRefSelf_AddressesSliceAddressInst.as_ref held = ok addresses)
    (is_ : mem.coreconvertAsRefSelf_ServersSliceServerRowInst.as_ref table = ok rows)
    (first : Usize) (servers : Slice Server) (i : Usize)
    (room : first.val + servers.length ≤ rows.length) :
    resolver.Resolver.begin_loop mem table held first servers i ⦃ _ => True ⦄ := by
  have most := rows.property
  unfold resolver.Resolver.begin_loop
  simp only [own, bind_ok]
  split
  · step as ⟨server, server_⟩
    step as ⟨here⟩
    refine WP.spec_bind (Pₘ := fun _ => True) (by cases here <;> simp) fun address _ => ?_
    step with view_returns lawful.servers is_ as ⟨view, back, view_, stored⟩
    subst view_
    step as ⟨place, place_⟩
    step as ⟨new, new_⟩
    step as ⟨next, next_⟩
    exact begin_loop_returns lawful own (stored new (by simp [new_])) first servers next
      (by simpa [new_] using room)
  · simp
termination_by servers.length - i.val
decreasing_by scalar_decr_tac

/-- `begin` returns when the servers fit in the places of the row. -/
theorem begin_returns (lawful : MemoryLawful mem) (tables : TablesOf mem r t) (shape : Shape r t)
    {slot : Usize} (inside : slot.val < t.lookups.length) {asked : fictionet_engine_dns.Lookup}
    (few : asked.servers.length ≤ r.settings.servers.val) :
    resolver.Resolver.begin mem r slot asked ⦃ _ => True ⦄ := by
  have places := shape.server_places inside
  unfold resolver.Resolver.begin
  step with first_returns (s := t.servers) (count := r.settings.servers) places
    as ⟨first, first_⟩
  simp only [Machines.as_micros_eq, lift, bind_ok]
  step as ⟨own⟩
  step as ⟨most⟩
  step with begin_loop_returns lawful tables.addresses tables.servers first asked.servers 0#usize
    (by simp only [Slice.length] at *; omega) as ⟨table⟩
  split <;> cases asked.edns <;> simp only [bind_ok] <;>
    step with view_returns lawful.lookups tables.lookups as ⟨view, back, view_, _⟩ <;>
    subst view_ <;> step*

end DnsResolver
