import DnsEngine.Effect.Resolver.Own
import DnsEngine.Effect.Resolver.ReplyWays
import DnsEngine.Lemmas.Resolver.OnlyAt

/-! # What a reply does to the lookup it is for -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' : resolver.Resolver M L S T C R D P} {t t' : Tables}

/-- What a call did to the lookup `x` at `slot`, with the reply to its query `a`. -/
private def Done (mem : resolver.Memory M L S T C R D P) (r r' : resolver.Resolver M L S T C R D P)
    (t : Tables) (slot place : Usize) (x : Held) (a : lookup.Attempt) (m : Dns.Message)
    (msg : message.Message) (taken : Taken) : Prop :=
  ∃ t' after x', Changes mem r r' t t' slot x.row after ∧ x.Replied r.now r.settings.sends_per_server a place m msg taken x' ∧
    OnlyAt r.settings t t' slot x'

section
variable {slot place : Usize} {row : lookup.LookupRow} {a : lookup.Attempt} {m : Dns.Message}
  {msg : message.Message} {taken : Taken} {s : lookup.ServerRow}

private theorem fault_done (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (rows : RowsFit r t) (here : t.lookups.val[slot.val]? = some row)
    (asked : (t.attemptsOf r.settings slot row)[place.val]? = some a)
    (from_ : (t.serversOf r.settings slot row)[a.server.val]? = some s)
    (whole : m.header.tc = false) (well : ¬ Refuses row m)
    (bad : m.rcode ≠ Dns.Rcode.noError ∧ m.rcode ≠ Dns.Rcode.nxDomain ∨
      (m.rcode = Dns.Rcode.noError ∨ m.rcode = Dns.Rcode.nxDomain) ∧
        message.Message.found msg row.question = ok .Bizarre)
    (run : resolver.Resolver.server_fault mem r slot place = ok (taken, r')) :
    Done mem r r' t slot place
      ⟨row, t.serversOf r.settings slot row, t.attemptsOf r.settings slot row⟩ a m msg taken := by
  obtain ⟨t', after, c, servers, way⟩ := server_fault_ok lawful tables here asked from_ run
  refine ⟨t', after, _, c, .fault _ _ s whole well bad from_ servers ?_, c.onlyAt rows rfl rfl⟩
  refine way.imp (fun ⟨none_, ended, after_, same⟩ => ⟨none_, ended, after_, ?_⟩)
    fun ⟨some_, again, left, count, less, _, after_, same⟩ =>
      ⟨some_, again, left, count, less, after_, same (by have := (rows slot row here).work; omega)⟩
  simp [after_, Tables.attemptsOf, same]

private theorem use_done (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (rows : RowsFit r t) (here : t.lookups.val[slot.val]? = some row)
    (asked : (t.attemptsOf r.settings slot row)[place.val]? = some a)
    (from_ : (t.serversOf r.settings slot row)[a.server.val]? = some s)
    (whole : m.header.tc = false) (well : ¬ Refuses row m)
    (fine : m.rcode = Dns.Rcode.noError ∨ m.rcode = Dns.Rcode.nxDomain) {found : message.Found}
    (finds : message.Message.found msg row.question = ok found)
    (run : use mem r slot place found = ok (taken, r')) :
    Done mem r r' t slot place
      ⟨row, t.serversOf r.settings slot row, t.attemptsOf r.settings slot row⟩ a m msg taken := by
  cases found with
  | Data new =>
    obtain ⟨⟨_, back⟩, takes, run⟩ := bind_ok_inv run
    obtain ⟨⟨_, puts⟩, place, run⟩ := bind_ok_inv run
    obtain rfl := Option.some.inj
      (here.symm.trans (row_put lawful.lookups tables.lookups takes place).1)
    cases ok_inj run
    have c := changes_row (after := { row with state := .Free }) lawful tables takes place rfl
    exact ⟨_, _, _, c, .found _ _ _ whole well fine finds ⟨rfl, rfl⟩, c.onlyRow rows rfl rfl rfl⟩
  | LeadsTo new =>
    obtain ⟨rfl, t', c, servers, -⟩ := follow_ok lawful tables here run
    exact ⟨t', _, _, c, .found _ _ _ whole well fine finds ⟨rfl, rfl⟩, c.onlyAt rows servers rfl⟩
  | Bizarre =>
    exact fault_done lawful tables rows here asked from_ whole well (.inr ⟨fine, finds⟩) run
  | NameError | NoData | Loop =>
    obtain ⟨rfl, t', c, servers, attempts⟩ := end_ok lawful tables here run
    exact ⟨t', _, _, c, .found _ _ _ whole well fine finds ⟨rfl, rfl⟩,
      c.onlyRow rows servers attempts rfl⟩

end

/-- `reply`: only the lookup whose query the reply answers changes, as `Replied` says. -/
theorem reply_ok (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (tables' : TablesOf mem r' t') (shape : Shape r t) {octets : Slice U8}
    {msg : message.Message} {m : Dns.Message} (read : ReadFrom octets msg m) {slot place : Usize}
    {x : Held} (at_ : t.held r.settings slot = some x)
    {a : lookup.Attempt} (asked : x.attempts[place.val]? = some a) {taken : Taken}
    (run : resolver.Resolver.reply mem r slot place msg = ok (taken, r')) :
    Keeps r r' t t' ∧ r'.now = r.now ∧ r'.draw = r.draw ∧ t'.connections = t.connections ∧
      ∃ x', x.Replied r.now r.settings.sends_per_server a place m msg taken x' ∧ OnlyAt r.settings t t' slot x' := by
  obtain ⟨row, here, rfl⟩ := Option.map_eq_some_iff.1 at_
  have inside := shape.server_places (List.getElem?_eq_some_iff.mp here).1
  have fits := shape.rows slot row here
  have own := (fits.attempts a (List.mem_of_getElem? asked)).1
  obtain ⟨s, from_⟩ : ∃ s, (t.serversOf r.settings slot row)[a.server.val]? = some s :=
    ⟨_, List.getElem?_eq_getElem (by have := fits.servers; simp [Tables.serversOf]; omega)⟩
  suffices ∃ oldest trips rows, Done mem { r with oldest, round_trips := trips } r'
      { t with roundTrips := rows } slot place
      ⟨row, t.serversOf r.settings slot row, t.attemptsOf r.settings slot row⟩ a m msg taken by
    obtain ⟨_, _, _, t₂, _, x', c, replied, there⟩ := this
    obtain rfl := c.tables.unique tables'
    obtain ⟨keeps, now_, draw, conns⟩ := c.keeps
    exact ⟨⟨keeps.opened, keeps.settings, keeps.addresses, keeps.ports⟩, now_, draw, conns, x',
      replied, there⟩
  cases reply_ways lawful tables read here asked run with
  | overTcp host remote cut route run =>
    obtain ⟨rfl, t₂, left, s, keep, less, from_, may, c, servers, -⟩ :=
      again_over_tcp_ok lawful tables here run
    exact ⟨r.oldest, r.round_trips, t.roundTrips, t₂, _, _, c,
      .overTcp _ _ _ _ cut route less fun place is_ => by
        cases ok_inj ((eligible_eq s true _).symm.trans may)
        split at is_ <;> cases is_
        exact ⟨s, from_, ‹_›⟩,
      c.onlyAt shape.rows (by simp [Tables.serversOf, servers]) rfl⟩
  | cut key cut route run =>
    obtain ⟨rfl, t₂, c, servers, attempts⟩ := end_ok lawful tables here run
    exact ⟨r.oldest, r.round_trips, t.roundTrips, t₂, _, _, c, .cut _ cut route,
      c.onlyRow shape.rows servers attempts rfl⟩
  | noEdns whole refuses needs run =>
    obtain ⟨rfl, t₂, c, servers, attempts⟩ := end_ok lawful tables here run
    exact ⟨r.oldest, r.round_trips, t.roundTrips, t₂, _, _, c,
      .noEdns whole refuses.1 needs (refuses.2.imp_right (·.1)),
      c.onlyRow shape.rows servers attempts rfl⟩
  | withoutEdns whole refuses needs run =>
    obtain ⟨rfl, t₂, left, _, less, at_, c, servers, -⟩ :=
      again_without_edns_ok lawful tables here run
    exact ⟨r.oldest, r.round_trips, t.roundTrips, t₂, _, _, c,
      .withoutEdns left _ whole refuses.1 needs
        (refuses.2.imp_right (·.imp_right (·.imp_right (·.resolve_right needs)))) less
        (fresh_same at_ fun _ _ => rfl), c.onlyAt shape.rows servers rfl⟩
  | fault whole well bad run =>
    exact ⟨r.oldest, r.round_trips, t.roundTrips,
      fault_done lawful tables shape.rows here asked from_ whole well (.inl bad) run⟩
  | measured _ _ _ oldest trips rows _ _ whole well fine finds _ _ tables₁ run =>
    exact ⟨oldest, trips, rows,
      use_done lawful tables₁ shape.rows here asked from_ whole well fine finds run⟩
  | read _ _ _ whole well fine finds run =>
    exact ⟨r.oldest, r.round_trips, t.roundTrips,
      use_done lawful tables shape.rows here asked from_ whole well fine finds run⟩

end DnsResolver
