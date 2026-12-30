import DnsEngine.Effect.Resolver.Begin
import DnsEngine.Effect.Resolver.Starts
import DnsEngine.Lemmas.Resolver.Acts

/-! # `take_above` returns, and the shape stays -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' : resolver.Resolver M L S T C R D P} {t : Tables}

/-- What `begin` leaves has its shape when the servers are some, fit in the places of the row,
and none is there twice. -/
private theorem begun_shape (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (shape : Shape r t) {slot : Usize} {asked : fictionet_engine_dns.Lookup}
    (some_ : asked.servers.val ≠ []) (few : asked.servers.val.length ≤ r.settings.servers.val)
    (apart : (asked.servers.val.map fun s => epOf(s.remote)).Nodup)
    (named : ∃ n : Dns.Name, n.Valid ∧ DnsQueryWire.nameOf asked.question = Dns.Name.flat n)
    (run : resolver.Resolver.begin mem r slot asked = ok r') : Shaped mem r' := by
  obtain ⟨inside, t', row, tables', rest, rest', lookups, ⟨deadline, -, row_⟩, others, news⟩ :=
    begin_ok lawful tables run
  have places := shape.server_places inside
  have remotes := begin_remotes (row := row) (by rw [row_]) news
  have long := congrArg List.length remotes
  have endpoints_ := congrArg
    (List.map fun e : fictionet_core.addresses.Endpoint => epOf(e)) remotes
  simp only [List.map_map] at endpoints_
  subst row_
  refine ⟨t', tables', Shape.of_same (shape.row lookups
    (.of_part few (by simpa [Tables.serversOf] using long) others (by omega))
    (congrArg Tables.attempts rest' ▸ .refl) (by rw [rest']) {
      apart := by rw [endpoints]; exact endpoints_ ▸ apart
      servers := by simpa using few
      asks := fun _ => by simpa [List.length_pos_iff] using some_
      work := by simp
      preferred := by simp
      attempts := by simp [Tables.attemptsOf]
      named := fun _ => named }) (by rw [rest])⟩

private theorem lookup_shape (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (shape : Shape r t) (asked : fictionet_engine_dns.Lookup)
    (named : ∃ n : Dns.Name, n.Valid ∧ DnsQueryWire.nameOf asked.question = Dns.Name.flat n) :
    resolver.Resolver.lookup mem r asked ⦃ _ r' => Shaped mem r' ⦄ := by
  have same : Shaped mem r := ⟨t, tables, shape⟩
  obtain ⟨sound, answers, iff⟩ := servers_rfc asked.servers r.settings.servers
  simp only [resolver.Resolver.lookup, answers, bind_ok, resolver.Resolver.with_handle,
    resolver.Resolver.free_row, tables.lookups]
  split
  · exact (WP.spec_ok _).2 same
  next sound_ =>
  obtain ⟨some_, few, -, apart⟩ := iff.1 (by simp at sound_; exact sound_.2.2)
  step as ⟨held⟩
  cases held <;> simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
  swap
  · exact (WP.spec_ok _).2 same
  step as ⟨free, free_⟩
  cases free with
  | none => exact (WP.spec_ok _).2 same
  | some slot =>
    obtain ⟨r', run, -⟩ := ok_of_spec (begin_returns lawful tables shape (free_ slot rfl) few)
    exact after_run run ((WP.spec_ok _).2 (begun_shape lawful tables shape some_ few apart named
      run))

private theorem reduce_udp_shape (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (shape : Shape r t) (handle : U64) (bytes : U16) :
    resolver.Resolver.reduce_udp mem r handle bytes ⦃ _ r' => Shaped mem r' ⦄ := by
  simp only [resolver.Resolver.reduce_udp, resolver.Resolver.with_handle, tables.lookups, bind_ok]
  step as ⟨held, held_⟩
  cases held with
  | none => exact (WP.spec_ok _).2 ⟨t, tables, shape⟩
  | some slot =>
    obtain ⟨row, at_⟩ : ∃ row, t.lookups.val[slot.val]? = some row :=
      ⟨_, List.getElem?_eq_getElem (held_ slot rfl)⟩
    have fits := shape.rows slot _ at_
    obtain ⟨_, back, puts, takes, place⟩ := row_open lawful tables at_
    refine after_run takes (after_run place ?_)
    refine WP.spec_bind (Pₘ := fun p => p.1 = row.state) (by cases row.state <;> simp) ?_
    rintro ⟨_, live⟩ rfl
    simp only [lookup.may_reduce, bind_ok]
    change (if _ then _ else _) ⦃ _ ⦄
    split
    · have changes := changes_row (after := row) lawful tables takes place rfl
      exact (WP.spec_ok _).2 ⟨_, changes.tables, changes.shape shape rfl rfl fits⟩
    · have changes :=
        changes_row (after := { row with udp_bytes := bytes }) lawful tables takes place rfl
      step with spend_shape lawful changes.tables (changes.shape shape rfl rfl { fits with })
        (List.getElem?_eq_some_iff.mp changes.at_).1 as ⟨r', t', tables', shape', _⟩
      exact ⟨t', tables', shape'⟩

private theorem opened_or_not_shape (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (shape : Shape r t) (own : fictionet_core.addresses.Address)
    (remote : fictionet_core.addresses.Endpoint) (link : connections.Link) :
    resolver.Resolver.opened_or_not mem r own remote link ⦃ _ r' => Shaped mem r' ⦄ := by
  simp only [resolver.Resolver.opened_or_not, connections.being_opened, tables.connections, bind_ok]
  step as ⟨found, found_⟩
  cases found with
  | none => exact (WP.spec_ok _).2 ⟨t, tables, shape⟩
  | some place =>
    have inside := found_ place rfl
    step with view_returns lawful.connections tables.connections as ⟨view, back, view_, stored⟩
    subst view_
    step as ⟨row, puts, row_, puts_⟩
    exact ⟨{ t with connections := puts _ },
      { tables with connections := stored _ (by simp [puts_]) }, { shape with }⟩

private theorem cancel_shape (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (shape : Shape r t) (handle : U64) :
    resolver.Resolver.take_above mem r (.Cancel handle) ⦃ _ r' => Shaped mem r' ⦄ := by
  simp only [resolver.Resolver.take_above, resolver.Resolver.with_handle, tables.lookups, bind_ok]
  step as ⟨held, held_⟩
  cases held with
  | none => exact (WP.spec_ok _).2 ⟨t, tables, shape⟩
  | some slot =>
    obtain ⟨row, at_⟩ : ∃ row, t.lookups.val[slot.val]? = some row :=
      ⟨_, List.getElem?_eq_getElem (held_ slot rfl)⟩
    obtain ⟨_, back, puts, takes, place⟩ := row_open lawful tables at_
    refine after_run takes (after_run place ?_)
    have changes := changes_row (after := { row with state := .Free }) lawful tables takes place rfl
    exact (WP.spec_ok _).2 ⟨_, changes.tables,
      changes.shape shape rfl rfl {
        shape.rows slot _ at_ with asks := by simp, named := by simp }⟩

theorem take_above_shape (lawful : MemoryLawful mem) (shaped : Shaped mem r) (input : Application)
    (named : ∀ asked, input = .Lookup asked → ∃ n : Dns.Name, n.Valid ∧
      DnsQueryWire.nameOf asked.question = Dns.Name.flat n) :
    resolver.Resolver.take_above mem r input ⦃ _ r' => Shaped mem r' ⦄ := by
  have ⟨t, tables, shape⟩ := shaped
  cases input with
  | Lookup asked => exact lookup_shape lawful tables shape asked (named asked rfl)
  | Cancel handle => exact cancel_shape lawful tables shape handle
  | ReduceUdp handle bytes => exact reduce_udp_shape lawful tables shape handle bytes
  | Entropy draw =>
    unfold resolver.Resolver.take_above
    cases held : r.draw with
    | none => exact (WP.spec_ok _).2 ⟨t, { tables with }, { shape with }⟩
    | some _ => exact (WP.spec_ok _).2 shaped
  | Connected key own remote =>
    simp only [resolver.Resolver.take_above, connections.with_key, tables.connections, bind_ok]
    step as ⟨held⟩
    cases held with
    | some _ => exact (WP.spec_ok _).2 shaped
    | none => exact opened_or_not_shape lawful tables shape own remote _
  | ConnectFailed own remote => exact opened_or_not_shape lawful tables shape own remote _
  | Closed key => exact closed_returns lawful shaped key _
  | Abort key => exact closed_returns lawful shaped key _

end DnsResolver
