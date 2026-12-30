import DnsEngine.Effect.Resolver.Closed
import DnsEngine.Effect.Resolver.SendsOne
import DnsEngine.Effect.Resolver.TcpWays
import DnsEngine.Effect.Resolver.UdpWays
import DnsEngine.Lemmas.Resolver.EachSlot
import DnsEngine.Lemmas.Resolver.Puts
import DnsEngine.Lemmas.Resolver.Shape
import DnsEngine.Record.Resolver.Blocked

/-! # What a lookup that is due does -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' r'' : resolver.Resolver M L S T C R D P} {t t' t'' : Tables}

/-- Lookups that had nothing to do yet wait on, and a draw that could not be used is
dropped. Over TCP its ID may be that of a query on the same connection. -/
structure Waits (r r' : resolver.Resolver M L S T C R D P) (t t' : Tables) : Prop
    extends Keeps r r' t t' where
  now : r'.now = r.now
  connections : t'.connections = t.connections
  draw : r'.draw = r.draw ∨ r'.draw = none ∧
    ∃ slot x, t.held r.settings slot = some x ∧ x.row.state = .Live ∧
      (x.row.tcp = true → Shared r.settings t x)
  held : Each r.settings t t' Held.Later

/-- The query `a`, with its wait, can go now from the lookup `x` to its server `s`. -/
def MaySend (r : resolver.Resolver M L S T C R D P) (t : Tables) (x : Held)
    (s : lookup.ServerRow) (a : lookup.Attempt) (wait : U64) : Prop :=
  r.draw = some a.draw ∧ a.sent = r.now ∧
  a.opt = (if x.row.edns then some x.row.udp_bytes else none) ∧
  Next x.row x.servers r.settings.sends_per_server a.server s ∧
  match a.route with
  | .Udp host remote => x.row.tcp = false ∧ host = ⟨s.local, a.draw.port⟩ ∧ remote = s.remote ∧
      PortFits t r.settings a.draw.port ∧ r.settings.retry_least_ms.val ≤ wait.val
  | .Tcp key => x.row.tcp = true ∧ wait = r.settings.tcp_wait_ms ∧
      (∃ conn ∈ t.connections.val, conn.link = .Open key ∧ conn.remote = s.remote) ∧
      ∀ slot y, t.held r.settings slot = some y → y.row.state = .Live →
        ∀ b ∈ y.attempts, b.route = .Tcp key → b.draw.id ≠ a.draw.id

/-- What the resolver changes when it gives `out`: it closes a connection, or one lookup that
is due acts. -/
def Gave (r r' : resolver.Resolver M L S T C R D P) (t t' : Tables) (out : Output) : Prop :=
  match out with
  | .Close key => r'.draw = r.draw ∧
      (Distinct t.connections.val → ∃ conn, HasKey key conn ∧
        Puts t.connections.val t'.connections.val conn { conn with link := .Free }) ∧
      (t'.held r.settings = t.held r.settings ∨
        Each r.settings t t' (Held.Forgot r.now · · key)) ∧
      MayClose r.settings t r.now key
  | out => ∃ slot x x', t.held r.settings slot = some x ∧ x.row.state = .Live ∧
      x.row.next.val ≤ r.now.val ∧ OnlyAt r.settings t t' slot x' ∧
      match out with
      | .Failed handle why => handle = x.row.handle ∧ why = .NoServers ∧
          (∀ k s, ¬ Next x.row x.servers r.settings.sends_per_server k s) ∧
          x' = x.become .Free ∧ r'.draw = r.draw ∧ t'.connections = t.connections
      | .Connect handle host remote => handle = x.row.handle ∧ r'.draw = r.draw ∧
          x.row.tcp = true ∧ (∃ k s, x.Asks r.settings k s ∧ s.remote = remote) ∧
          Unconnected r.settings t x ∧ (∃ conn deadline, conn.link = .Free ∧
            deadline.val = r.now.val + r.settings.tcp_wait_ms.val ∧
            Puts t.connections.val t'.connections.val conn
              { link := .Opening deadline, «local» := host, remote }) ∧
          ∃ left : Usize, left.val = x.row.remaining.val - 1 ∧
            x' = { x with row := { x.row with remaining := left } }
      | .Query handle route id question opt => ∃ s a wait, MaySend r t x s a wait ∧
          handle = x.row.handle ∧ route = a.route ∧ id = a.draw.id ∧ opt = a.opt ∧
          names.Name.with_case x.row.question.name a.draw.case = ok question.name ∧
          question = { x.row.question with «name» := question.name } ∧
          x.Sent x' r.settings.sends_per_server a wait ∧ r'.draw = none ∧
          t'.connections = t.connections
      | .Close _ => False

/-- A lookup may stay as it is. -/
theorem Held.Later.refl (x : Held) : x.Later x := ⟨x.row.next, le_rfl, fun _ => rfl, rfl⟩

theorem Waits.refl : Waits r r t t :=
  { opened := rfl, settings := rfl, addresses := rfl, ports := rfl, now := rfl, connections := rfl
    draw := .inl rfl
    held := fun slot => by
      cases held : t.held r.settings slot with
      | none => rfl
      | some x => exact ⟨x, rfl, .refl x⟩ }

theorem Waits.trans (one : Waits r r' t t') (two : Waits r' r'' t' t'') : Waits r r'' t t'' where
  opened := two.opened.trans one.opened
  settings := two.settings.trans one.settings
  addresses := two.addresses.trans one.addresses
  ports := two.ports.trans one.ports
  now := two.now.trans one.now
  connections := two.connections.trans one.connections
  draw := two.draw.elim (fun same => same ▸ one.draw) fun ⟨none_, slot, y, at_, live, shares⟩ => by
    simp only [Shared, one.settings, one.connections] at at_ shares
    obtain ⟨x, was, _, -, -, rfl⟩ := one.held.back at_
    refine .inr ⟨none_, slot, x, was, live, fun tcp => ?_⟩
    obtain ⟨k, s, key, asks, way, other, z, at', on⟩ := shares tcp
    obtain ⟨_, was', _, -, -, rfl⟩ := one.held.back at'
    exact ⟨k, s, key, asks, way, other, _, was', on⟩
  held slot := by
    have first := one.held slot
    have second := two.held slot
    rw [one.settings] at second
    cases held : t.held r.settings slot with
    | none => simp only [held] at first; simpa only [first] using second
    | some x =>
      simp only [held] at first
      obtain ⟨y, held', next, less, same, rfl⟩ := first
      simp only [held'] at second
      obtain ⟨z, held'', next', less', same', rfl⟩ := second
      exact ⟨_, held'', next', less.trans less', fun tcp => (same' tcp).trans (same tcp), rfl⟩

/-- Lookups that wait on are in the way of a connection as before. -/
theorem InUse.waits (waits : Waits r r' t t') {key : U64}
    {remote : fictionet_core.addresses.Endpoint} (used : InUse r.settings t r.now key remote) :
    InUse r'.settings t' r'.now key remote := by
  obtain ⟨slot, x, held, live, tcp, way⟩ := used
  have := waits.held slot
  rw [held] at this
  obtain ⟨_, held', _, -, -, rfl⟩ := this
  rw [waits.settings, waits.now]
  exact ⟨slot, _, held', live, tcp, way⟩

theorem Rests.waits (waits : Waits r r' t t') {slot : Usize}
    (rests : Rests r.settings t r.now r.draw slot) : Rests r'.settings t' r'.now r'.draw slot := by
  intro x' held' live
  rw [waits.settings] at held'
  obtain ⟨x, held, next, less, -, rfl⟩ := waits.held.back held'
  rw [waits.now]
  refine (rests x held live).imp (·.trans_le less) (.imp (fun none_ => ?_) ?_)
  · exact waits.draw.elim (·.trans none_) And.left
  · intro blocked
    rw [waits.settings]
    exact blocked.stays waits.connections fun _ _ used =>
      waits.settings ▸ waits.now ▸ used.waits waits

/-- `act`, for a lookup that is due: with no output it waits on, or the draw is dropped. -/
theorem act_ok (lawful : MemoryLawful mem) (tables : TablesOf mem r t) (shape : Shape r t)
    {slot : Usize} {row : lookup.LookupRow} (going : t.Going slot row)
    (due : row.next.val ≤ r.now.val) {out : Option Output}
    (run : resolver.Resolver.act mem r slot = ok (out, r')) :
    ∃ t', TablesOf mem r' t' ∧ match out with
      | none => Waits r r' t t' ∧ Shape r' t' ∧ t'.lookups.val.length = t.lookups.val.length ∧
          Rests r'.settings t' r'.now r'.draw slot
      | some out => Keeps r r' t t' ∧ r'.now = r.now ∧ Gave r r' t t' out := by
  have ⟨at_, live⟩ := going
  have fits := shape.rows slot row at_
  have held := going.held (set := r.settings)
  have apart : ∀ slot row, t.Going slot row → (endpoints (t.serversOf r.settings slot row)).Nodup :=
    fun slot row going => (shape.rows slot row going.1).apart
  obtain ⟨none_, rfl, t', c, servers, attempts⟩ | ⟨some_, servers, over, gives, round, run⟩ :=
    act_ways lawful tables at_ fits.apart run
  · obtain ⟨keeps, now, draw, connections⟩ := c.keeps
    exact ⟨t', c.tables, keeps, now, slot, _, _, held, live, due,
      c.onlyRow shape.rows servers attempts rfl, rfl, rfl, none_, rfl, draw, connections⟩
  split at run <;> rename_i tcp
  · cases tcp_ways tables at_ apart live tcp gives round some_ run with
    | waits why =>
      exact ⟨t, tables, .refl, shape, rfl, fun x is_ _ => by
        cases held.symm.trans is_; exact .inr why⟩
    | drops shared =>
      exact ⟨t, { tables with }, { Waits.refl (r := r) (t := t) with
          draw := .inr ⟨rfl, slot, _, held, live, fun _ => shared⟩ },
        { shape with }, rfl, fun _ _ _ => .inr (.inl rfl)⟩
    | sends k s draw key chosen holds way free sent =>
      obtain ⟨t', x', question, rfl, cased, is_, tables', keeps, now, draw', connections, changed,
        sent⟩ := sends_one lawful tables shape.rows at_ sent
      refine ⟨t', tables', keeps, now, slot, _, x', held, live, due, changed, s,
        { route := .Tcp key, draw, opt := _, sent := r.now, server := k }, r.settings.tcp_wait_ms,
        ⟨holds, rfl, rfl, chosen, tcp, rfl, way, ?_⟩, rfl, rfl, rfl, rfl,
        cased, is_, sent, draw', connections⟩
      intro other y held' live' b flies on same
      obtain ⟨row', at_', rfl⟩ := Option.map_eq_some_iff.1 held'
      exact Bool.false_ne_true
        ((id_taken_ok tables free).2 ⟨other, row', ⟨at_', live'⟩, b, flies, on, same⟩)
    | connects server place s chosen none_ free asks =>
      obtain ⟨conn, there, free⟩ := free
      obtain ⟨_, conns, t', left, less, rfl, c, servers, attempts, deadline, late, set⟩ :=
        connect_ok lawful tables at_ chosen.1 asks
      obtain ⟨keeps, now, draw, connections⟩ := c.keeps
      exact ⟨t', c.tables, ⟨keeps.1, keeps.2, keeps.3, keeps.4⟩, now, slot, _, _, held, live, due,
        c.onlyRow shape.rows servers attempts rfl, rfl, draw, tcp, ⟨_, s, chosen, rfl⟩, none_,
        ⟨conn, deadline, free, late, _, there, connections ▸ set⟩, left, less, rfl⟩
    | closes key answer conn member link unused none_ full closed =>
      have why : MayClose r.settings t r.now key := ⟨conn, member, .inr ⟨link, unused, .inr
        ⟨full, slot, _, held, live, tcp, due, some_, none_⟩⟩⟩
      obtain ⟨-, rfl, two⟩ | ⟨-, t', tables', keeps, now, draw, forgot, conn, link, puts⟩ :=
        closed_ok lawful tables shape closed
      · refine ⟨t, tables, Waits.refl.toKeeps, rfl, rfl, fun distinct => ?_, .inl rfl, why⟩
        obtain ⟨other, member', link'⟩ := two conn member link
        cases link.symm.trans (distinct.one member member' (.inl link) (.inr link') ▸ link')
      · exact ⟨t', tables', keeps, now, draw, fun _ => ⟨conn, .inl link, puts⟩, .inr forgot, why⟩
  · cases udp_ways lawful tables at_ fits.apart gives round some_ run with
    | @waits _ t' next later none_ c servers attempts =>
      obtain ⟨keeps, now, draw, connections⟩ := c.keeps
      have changed := c.onlyRow shape.rows servers attempts rfl
      refine ⟨t', c.tables, { keeps with now, connections, draw := .inl draw, held := ?_ }, ?_,
        by rw [c.lookups, List.length_set], fun x is_ _ => ?_⟩
      · intro other
        by_cases same : other = slot
        · subst same
          rw [held]
          exact ⟨_, changed.1, next, due.trans later.le, fun is_ => absurd is_ (by simpa using tcp), rfl⟩
        · rw [changed.2 other same]
          exact Waits.refl (r := r) |>.held other
      · obtain ⟨_, _, _, rfl⟩ := c.rest
        obtain ⟨_, _, _, rfl⟩ := c.tablesRest
        cases servers
        cases attempts
        exact { shape.row c.lookups .refl .refl rfl { fits with } with }
      · rw [keeps.settings, changed.1] at is_
        cases is_
        exact .inl (now ▸ later)
    | noDraw _ _ _ _ none_ =>
      exact ⟨t, tables, .refl, shape, rfl, fun _ _ _ => .inr (.inl none_)⟩
    | drops =>
      exact ⟨t, { tables with }, { Waits.refl (r := r) (t := t) with
          draw := .inr ⟨rfl, slot, _, held, live, fun is_ => absurd is_ tcp⟩ },
        { shape with }, rfl, fun _ _ _ => .inr (.inl rfl)⟩
    | sends k s draw mean wait chosen _ holds fit _ waits sent =>
      obtain ⟨t', x', question, rfl, cased, is_, tables', keeps, now, draw', connections, changed,
        sent⟩ := sends_one lawful tables shape.rows at_ sent
      have least := shape.settings.retry.2
      exact ⟨t', tables', keeps, now, slot, _, x', held, live, due, changed, s,
        { route := .Udp _ _, draw, opt := _, sent := r.now, server := k }, wait,
        ⟨holds, rfl, rfl, chosen, by simpa using tcp, rfl, rfl, fit, by
          simp only [Dns.Resolver.TimeoutOk] at waits; omega⟩, rfl, rfl, rfl, rfl,
        cased, is_, sent, draw', connections⟩

end DnsResolver
