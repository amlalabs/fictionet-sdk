import DnsEngine.Lemmas.Resolver.Closed
import DnsEngine.Lemmas.Resolver.Sent
import DnsEngine.Top.Resolver.RoundTrip

/-! # A lookup that is due acts, and the shape stays -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' : resolver.Resolver M L S T C R D P} {t t' : Tables} {slot : Usize}
  {row after : lookup.LookupRow}

/-- What `Changes` leaves has its shape when the row fits. -/
theorem Changes.shape_own (c : Changes mem r r' t t' slot row after) (shape : Shape r t)
    (servers : OnlyOwn slot.val r.settings.servers.val t.servers.val t'.servers.val)
    (attempts : OnlyOwn slot.val r.settings.work.val t.attempts.val t'.attempts.val)
    (fits : RowFits r.settings r.now after (t'.serversOf r.settings slot after)
      (t'.attemptsOf r.settings slot after)) : Shape r' t' := by
  obtain ⟨_, _, _, rfl⟩ := c.rest
  obtain ⟨_, _, _, rfl⟩ := c.tablesRest
  exact Shape.of_same (shape.row c.lookups servers attempts rfl fits) rfl

/-- The same when only the row changed. -/
theorem Changes.shape (c : Changes mem r r' t t' slot row after) (shape : Shape r t)
    (servers : t'.servers = t.servers) (attempts : t'.attempts = t.attempts)
    (fits : RowFits r.settings r.now after (t.serversOf r.settings slot after)
      (t.attemptsOf r.settings slot after)) : Shape r' t' :=
  c.shape_own shape (servers ▸ .refl) (attempts ▸ .refl)
    (by simpa only [Tables.serversOf, Tables.attemptsOf, servers, attempts] using fits)

/-- The row at `slot` can be written. -/
theorem row_open (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (at_ : t.lookups.val[slot.val]? = some row) : ∃ view back puts,
      mem.coreconvertAsMutSelf_LookupsSliceLookupRowInst.as_mut r.lookups = ok (view, back) ∧
      Slice.index_mut_usize view slot = ok (row, puts) := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  obtain ⟨⟨_, back⟩, takes, rfl, -⟩ := ok_of_spec (view_returns lawful.lookups tables.lookups)
  obtain ⟨⟨_, puts⟩, place, rfl, -⟩ :=
    ok_of_spec (Slice.index_mut_usize_spec t.lookups slot inside)
  exact ⟨_, back, puts, takes, place⟩

/-- `spend` returns, and the shape stays. -/
theorem spend_shape (lawful : MemoryLawful mem) (tables : TablesOf mem r t) (shape : Shape r t)
    (inside : slot.val < t.lookups.length) : resolver.Resolver.spend mem r slot
      ⦃ r' => ∃ t', TablesOf mem r' t' ∧ Shape r' t' ∧ t'.lookups.length = t.lookups.length ⦄ := by
  obtain ⟨r', run, -⟩ := ok_of_spec (spend_returns lawful tables inside)
  have at_ := List.getElem?_eq_getElem (l := t.lookups.val) inside
  have fits := shape.rows slot _ at_
  obtain ⟨t', left, less, changes, servers, attempts⟩ := spend_ok lawful tables at_ run
  rw [run, WP.spec_ok]
  exact ⟨t', changes.tables, changes.shape shape servers attempts { fits with
    work := by have := fits.work; simp only; omega }, by simp [changes.lookups]⟩

/-- What `act` leaves: tables with their shape, and other rows only when it gives something. -/
def Acted (mem : resolver.Memory M L S T C R D P) (r : resolver.Resolver M L S T C R D P)
    (t : Tables) (slot : Usize) (out : Option Output) (r' : resolver.Resolver M L S T C R D P) :
    Prop :=
  ∃ t', TablesOf mem r' t' ∧ Shape r' t' ∧ (out = none → r'.now = r.now ∧
    ∃ after, t'.lookups.val = t.lookups.val.set slot.val after)

theorem Acted.of_some {out : Output} (shaped : Shaped mem r') : Acted mem r t slot (some out) r' :=
  let ⟨t', tables, shape⟩ := shaped
  ⟨t', tables, shape, fun none_ => by cases none_⟩

/-- At most the draw is gone. -/
theorem Acted.of_none (tables : TablesOf mem r t) (shape : Shape r t)
    (at_ : t.lookups.val[slot.val]? = some row) (draw : Option Draw) :
    ok ((none : Option Output), { r with draw }) ⦃ out r' => Acted mem r t slot out r' ⦄ :=
  (WP.spec_ok _).2 ⟨t, { tables with }, shape.of_same rfl, fun _ => ⟨rfl, row, by
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp at_; simp⟩⟩

private theorem mean_returns (shape : Shape r t) (host : fictionet_core.addresses.Address)
    (server : fictionet_core.addresses.Endpoint) : round_trips.mean t.roundTrips host server
      ⦃ found => ∀ mean, found = some mean → mean.val ≤ 2 ^ 61 ⦄ := by
  obtain ⟨found, run, is_⟩ := mean_rfc t.roundTrips host server
  rw [run, WP.spec_ok]
  rintro mean rfl
  obtain ⟨pair, member, -, rfl⟩ := is_
  exact shape.means pair member

private theorem guess_returns (shape : Shape r t) {found : Option U64} :
    (∀ mean, found = some mean → mean.val ≤ 2 ^ 61) → (match found with
      | none => ok r.settings.first_round_trip_ms
      | some mean => ok mean : Result U64) ⦃ expected => expected.val ≤ 2 ^ 61 ⦄ := by
  intro short
  have := shape.settings.first
  cases found with
  | none => exact (WP.spec_ok _).2 (by omega)
  | some mean => exact (WP.spec_ok _).2 (short mean rfl)

section

variable (lawful : MemoryLawful mem) (tables : TablesOf mem r t) (shape : Shape r t)
  (at_ : t.lookups.val[slot.val]? = some row)
include lawful tables shape at_

theorem connect_shape {server place : Usize} (known : server.val < row.servers.val)
    (free : place.val < t.connections.length) :
    resolver.Resolver.connect mem r slot server place ⦃ _ r' => Shaped mem r' ⦄ := by
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  have few := (shape.rows slot row at_).servers
  have places := shape.server_places inside
  have wait := shape.settings.tcpWait
  have now := shape.now
  unfold resolver.Resolver.connect
  step with servers_of_returns tables shape at_ as ⟨servers, servers_⟩
  have long : servers.length = row.servers.val := by
    simp [servers_, Tables.serversOf]; omega
  step as ⟨asked, asked_⟩
  step as ⟨until_, until__⟩
  step with view_returns lawful.connections tables.connections as ⟨view, back, view_, stored⟩
  subst view_
  step as ⟨links, links_⟩
  step with spend_shape (t := { t with connections := links })
    (r := { r with connections := back links }) lawful
    { tables with connections := stored _ (by simp [links_]) } (Shape.of_same { shape with } rfl)
    inside as ⟨after, t', tables', shape', many⟩
  simp only [tables'.lookups, bind_ok]
  step as ⟨last, last_⟩
  exact ⟨t', tables', shape'⟩

private theorem act_udp_shape (left : 0 < row.remaining.val) (over : Bool) :
    resolver.Resolver.act_udp mem r slot over ⦃ out r' => Acted mem r t slot out r' ⦄ := by
  have fits := shape.rows slot row at_
  have now := shape.now
  have retry := shape.settings.retry
  unfold resolver.Resolver.act_udp
  simp only [tables.lookups, tables.ports, tables.roundTrips, (slice_index_iff _ _ _).2 at_,
    bind_ok]
  step with servers_of_returns tables shape at_ as ⟨servers, servers_⟩
  step as ⟨ready, may⟩
  cases ready with
  | Err earliest =>
    obtain ⟨_, back, puts, takes, place⟩ := row_open lawful tables at_
    refine after_run takes (after_run place ?_)
    have changes :=
      changes_row (after := { row with next := earliest }) lawful tables takes place rfl
    exact (WP.spec_ok _).2 ⟨_, changes.tables, changes.shape shape rfl rfl { fits with },
      fun _ => ⟨rfl, _, changes.lookups⟩⟩
  | Ok server =>
    have may := may server rfl
    cases held : r.draw with
    | none => exact Acted.of_none tables shape at_ r.draw
    | some draw =>
      step as ⟨used⟩
      step with port_taken_returns tables shape as ⟨taken⟩
      split
      · exact Acted.of_none tables shape at_ none
      step with servers_of_returns tables shape at_ as ⟨servers', servers'_⟩
      obtain ⟨asked, at_', -⟩ := id may
      rw [servers_, ← servers'_] at at_'
      simp only [(slice_index_iff _ _ _).2 at_', bind_ok]
      step with mean_returns shape as ⟨found, short⟩
      refine WP.spec_bind (guess_returns shape short) fun expected expected_ => ?_
      step as ⟨more, more_⟩
      step as ⟨half, half_⟩
      step as ⟨wait, wait_⟩
      have bounded : (if wait < r.settings.retry_least_ms then ok r.settings.retry_least_ms
          else if wait > resolver.RETRY_MOST_MS then ok resolver.RETRY_MOST_MS else ok wait)
          ⦃ wait' => wait'.val ≤ 300000 ⦄ := by
        simp only [resolver.RETRY_MOST_MS]
        split <;> [skip; split] <;> simp only [WP.spec_ok] <;> scalar_tac
      step with bounded as ⟨wait', wait'_⟩
      step with send_shape (wait := wait') lawful tables shape at_ left servers_ may
        (by scalar_tac) as ⟨out, r', shaped⟩
      exact .of_some shaped

private theorem act_tcp_loop_shape (left : 0 < row.remaining.val) (over opening : Bool)
    {servers : Slice lookup.ServerRow} (servers_ : servers.val = t.serversOf r.settings slot row)
    (i : Usize) :
    resolver.Resolver.act_tcp_loop mem r.opened r.now r.draw r.oldest r.settings.servers
      r.settings.work r.settings.udp_reply_bytes r.settings.retry_least_ms
      r.settings.first_round_trip_ms r.settings.sends_per_server r.settings.tcp_wait_ms r.lookups
      r.servers r.attempts r.connections r.round_trips r.addresses r.ports slot over row
      r.settings.sends_per_server servers t.connections opening i
      ⦃ out r' => Acted mem r t slot out r' ⦄ := by
  have now := shape.now
  have wait := shape.settings.tcpWait
  unfold resolver.Resolver.act_tcp_loop
  dsimp only
  split
  · step as ⟨next, may⟩
    split
    · step as ⟨asked, asked_⟩
      step as ⟨way⟩
      cases way with
      | Open key =>
        cases held : r.draw with
        | none => exact Acted.of_none tables shape at_ none
        | some draw =>
          have tables' : TablesOf mem { r with draw := some draw } t := { tables with }
          have shape' : Shape { r with draw := some draw } t := shape.of_same rfl
          step with id_taken_returns tables' shape' as ⟨taken⟩
          split
          · exact Acted.of_none tables shape at_ none
          · step with send_shape (wait := r.settings.tcp_wait_ms) lawful tables' shape' at_ left
              servers_ (may ‹_›) (by simp only; scalar_tac) as ⟨out, r', shaped⟩
            exact .of_some shaped
      | Opening =>
        step as ⟨next, next_⟩
        exact act_tcp_loop_shape left over _ servers_ next
      | None =>
        step as ⟨next, next_⟩
        exact act_tcp_loop_shape left over _ servers_ next
    · step as ⟨next, next_⟩
      exact act_tcp_loop_shape left over _ servers_ next
  split
  · exact Acted.of_none tables shape at_ r.draw
  step as ⟨found, may⟩
  cases found with
  | none => exact Acted.of_none tables shape at_ r.draw
  | some server =>
    obtain ⟨_, at_', -⟩ := may server rfl
    have known : server.val < row.servers.val := by
      have := (List.getElem?_eq_some_iff.mp at_').1
      simp only [servers_, Tables.serversOf, List.length_take] at this
      omega
    step as ⟨place, place_⟩
    cases place with
    | some place =>
      step with connect_shape lawful tables shape at_ known (place_ place rfl) as ⟨out, r', shaped⟩
      exact .of_some shaped
    | none =>
      step with out_of_use_returns tables shape as ⟨idle⟩
      cases idle with
      | none => exact Acted.of_none tables shape at_ r.draw
      | some key =>
        step with closed_returns lawful ⟨t, tables, shape⟩ as ⟨_, r', shaped⟩
        exact .of_some shaped
termination_by servers.length - i.val
decreasing_by all_goals scalar_decr_tac

private theorem act_tcp_shape (left : 0 < row.remaining.val) (over : Bool) :
    resolver.Resolver.act_tcp mem r slot over ⦃ out r' => Acted mem r t slot out r' ⦄ := by
  unfold resolver.Resolver.act_tcp
  simp only [tables.lookups, tables.connections, (slice_index_iff _ _ _).2 at_, bind_ok]
  step with servers_of_returns tables shape at_ as ⟨servers, servers_⟩
  exact act_tcp_loop_shape lawful tables shape at_ left over false servers_ _

/-- `act` returns for a lookup that has work left, and the shape stays. -/
theorem act_shape (left : 0 < row.remaining.val) :
    resolver.Resolver.act mem r slot ⦃ out r' => Acted mem r t slot out r' ⦄ := by
  have fits := shape.rows slot row at_
  unfold resolver.Resolver.act
  simp only [tables.lookups, (slice_index_iff _ _ _).2 at_, bind_ok]
  step with servers_of_returns tables shape at_ as ⟨servers, servers_⟩
  step as ⟨over⟩
  step as ⟨found⟩
  cases found <;> simp only [Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  · obtain ⟨_, back, puts, takes, place⟩ := row_open lawful tables at_
    refine after_run takes (after_run place ?_)
    have changes := changes_row (after := { row with state := .Free }) lawful tables takes place rfl
    exact (WP.spec_ok _).2 <| .of_some ⟨_, changes.tables,
      changes.shape shape rfl rfl { fits with asks := by simp, named := by simp }⟩
  · split
    · exact act_tcp_shape lawful tables shape at_ left over
    · exact act_udp_shape lawful tables shape at_ left over

end

end DnsResolver
