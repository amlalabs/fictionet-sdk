import DnsEngine.Record.Resolver.Memory

/-! # A call that changes one lookup -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' r'' : resolver.Resolver M L S T C R D P} {t t' t'' : Tables} {slot : Usize}
  {row after last : lookup.LookupRow}

/-- From `r` with the tables `t` to `r'` with `t'`, only the lookup at `slot` changed, from
`row` to `after`, with its own servers and queries. -/
structure Changes (mem : resolver.Memory M L S T C R D P) (r r' : resolver.Resolver M L S T C R D P)
    (t t' : Tables) (slot : Usize) (row after : lookup.LookupRow) : Prop where
  tables : TablesOf mem r' t'
  rest : ∃ l s a, r' = { r with lookups := l, servers := s, attempts := a }
  tablesRest : ∃ l s a, t' = { t with lookups := l, servers := s, attempts := a }
  before : t.lookups.val[slot.val]? = some row
  lookups : t'.lookups.val = t.lookups.val.set slot.val after
  room : after.servers = row.servers
  servers : ∀ j, j < slot.val * r.settings.servers.val ∨
    slot.val * r.settings.servers.val + row.servers.val ≤ j → t'.servers.val[j]? = t.servers.val[j]?
  attempts : ∀ j, j < slot.val * r.settings.work.val ∨
    slot.val * r.settings.work.val + r.settings.work.val ≤ j →
      t'.attempts.val[j]? = t.attempts.val[j]?

namespace Changes

theorem at_ (c : Changes mem r r' t t' slot row after) :
    t'.lookups.val[slot.val]? = some after := by
  rw [c.lookups, List.getElem?_set_self (List.getElem?_eq_some_iff.mp c.before).1]

theorem trans (one : Changes mem r r' t t' slot row after)
    (two : Changes mem r' r'' t' t'' slot after last) :
    Changes mem r r'' t t'' slot row last := by
  obtain ⟨l, s, a, rfl⟩ := one.rest
  obtain ⟨l', s', a', rfl⟩ := two.rest
  have tablesRest : ∃ l s a, t'' = { t with lookups := l, servers := s, attempts := a } := by
    obtain ⟨_, _, _, rfl⟩ := one.tablesRest
    obtain ⟨l, s, a, rfl⟩ := two.tablesRest
    exact ⟨l, s, a, rfl⟩
  exact {
    tables := two.tables, rest := ⟨l', s', a', rfl⟩, tablesRest, before := one.before
    lookups := by rw [two.lookups, one.lookups, List.set_set]
    room := two.room.trans one.room
    servers := fun j out => (two.servers j (one.room ▸ out)).trans (one.servers j out)
    attempts := fun j out => (two.attempts j out).trans (one.attempts j out) }

end Changes

/-- A new row for the lookup at `slot`, and no other write. -/
theorem changes_row (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    {view : Slice lookup.LookupRow} {back : Slice lookup.LookupRow → L}
    {puts : lookup.LookupRow → Slice lookup.LookupRow}
    (takes : mem.coreconvertAsMutSelf_LookupsSliceLookupRowInst.as_mut r.lookups = ok (view, back))
    (place : Slice.index_mut_usize view slot = ok (row, puts))
    (room : after.servers = row.servers) :
    Changes mem r { r with lookups := back (puts after) } t { t with lookups := puts after }
      slot row after := by
  obtain ⟨before, writes⟩ := row_put lawful.lookups tables.lookups takes place
  exact {
    tables := { tables with lookups := (writes after).1 }
    rest := ⟨_, _, _, rfl⟩, tablesRest := ⟨_, _, _, rfl⟩, before, lookups := (writes after).2, room
    servers := fun _ _ => rfl, attempts := fun _ _ => rfl }

/-- A new row for the lookup at `slot`, new rows for its servers, and no other write. -/
theorem changes_servers (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (before : t.lookups.val[slot.val]? = some row) {view : Slice lookup.LookupRow}
    {back : Slice lookup.LookupRow → L} {found : lookup.LookupRow}
    {puts : lookup.LookupRow → Slice lookup.LookupRow}
    (takes : mem.coreconvertAsMutSelf_LookupsSliceLookupRowInst.as_mut r.lookups = ok (view, back))
    (place : Slice.index_mut_usize view slot = ok (found, puts))
    {all own : Slice lookup.ServerRow} {back' : Slice lookup.ServerRow → S}
    {puts' : Slice lookup.ServerRow → Slice lookup.ServerRow} {first last : Usize}
    (takes' : mem.coreconvertAsMutSelf_ServersSliceServerRowInst.as_mut r.servers = ok (all, back'))
    (product : slot * r.settings.servers = ok first) (sum : first + found.servers = ok last)
    (part : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice lookup.ServerRow) all
      { start := first, «end» := last } = ok (own, puts')) :
    row = found ∧ own.val = t.serversOf r.settings slot row ∧
      ∀ (after : lookup.LookupRow) (new : Slice lookup.ServerRow), after.servers = row.servers →
        new.val.length = own.val.length → ∃ t',
        Changes mem r { r with lookups := back (puts after), servers := back' (puts' new) } t t'
          slot row after ∧
        t'.serversOf r.settings slot row = new.val ∧ t'.attempts = t.attempts := by
  obtain ⟨before', writes⟩ := row_put lawful.lookups tables.lookups takes place
  obtain rfl := Option.some.inj (before.symm.trans before')
  obtain ⟨own_, writes'⟩ := range_put lawful.servers tables.servers takes' sum part
  rw [mul_val product] at own_ writes'
  refine ⟨rfl, own_, fun after new room same => ?_⟩
  obtain ⟨stored, inside, outside⟩ := writes' new same
  exact ⟨{ t with lookups := puts after, servers := puts' new }, {
      tables := { tables with lookups := (writes after).1, servers := stored }
      rest := ⟨_, _, _, rfl⟩, tablesRest := ⟨_, _, _, rfl⟩, before, lookups := (writes after).2
      room, servers := outside, attempts := fun _ _ => rfl }, inside, rfl⟩


end DnsResolver
