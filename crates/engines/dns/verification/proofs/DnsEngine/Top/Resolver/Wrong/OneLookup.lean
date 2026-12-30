import DnsEngine.Effect.Resolver.Gives
import DnsEngine.Effect.Resolver.Takes
import DnsEngine.Lemmas.Resolver.Story.Closes
import DnsEngine.Top.Resolver.Returns

/-! # A resolver with one lookup, over TCP

What `give` does for the lookup, and what the program's calls then change. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver.Wrong

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P} {t : Tables} {slot : Usize} {x : Held}

/-- The lookup `x`, over TCP, is the one there is. -/
structure Alone (r : resolver.Resolver M L S T C R D P) (t : Tables) (slot : Usize)
    (x : Held) : Prop where
  at_ : t.held r.settings slot = some x
  live : x.row.state = .Live
  tcp : x.row.tcp = true
  others : ∀ other y, other ≠ slot → t.held r.settings other = some y → y.row.state = .Free

theorem Alone.is (one : Alone r t slot x) {other : Usize} {y : Held}
    (at_ : t.held r.settings other = some y) (used : y.row.state ≠ .Free) : other = slot ∧ y = x := by
  by_cases same : other = slot
  · subst same
    exact ⟨rfl, Option.some.inj (at_.symm.trans one.at_)⟩
  · exact absurd (one.others other y same at_) used

/-- With `out` the lookup `x` asked for a connection, or sent a query. -/
def Acted (mem : resolver.Memory M L S T C R D P) (r r' : resolver.Resolver M L S T C R D P)
    (t t' : Tables) (slot : Usize) (x x' : Held) (out : Output) : Prop :=
  TablesOf mem r' t' ∧ Shape r' t' ∧ Keeps r r' t t' ∧ r'.now = r.now ∧ Alone r' t' slot x' ∧
    ((∃ handle host remote, out = .Connect handle host remote ∧ Unconnected r.settings t x ∧
        (∃ k s, x.Asks r.settings k s ∧ s.remote = remote) ∧
        (∃ conn deadline, conn.link = .Free ∧ Puts t.connections.val t'.connections.val conn
          { link := .Opening deadline, «local» := host, remote }) ∧
        ∃ left : Usize, left.val = x.row.remaining.val - 1 ∧
          x' = { x with row := { x.row with remaining := left } }) ∨
      ∃ s a key, a.sent = r.now ∧ x.Asks r.settings a.server s ∧ a.route = .Tcp key ∧
        (∃ conn ∈ t.connections.val, conn.link = .Open key ∧ conn.remote = s.remote) ∧
        x.Sent x' r.settings.sends_per_server a r.settings.tcp_wait_ms ∧
        t'.connections = t.connections)

/-- When the lookup is due, there is a draw and a place is free, the lookup asks for a connection or
sends a query. -/
theorem acts (lawful : MemoryLawful mem) (tables : TablesOf mem r t) (shape : Shape r t)
    (one : Alone r t slot x) (goes : x.Goes r.now) (due : x.row.next.val ≤ r.now.val)
    (asks : ∃ k s, x.Asks r.settings k s) (draw : r.draw ≠ none)
    (alone : ¬ Shared r.settings t x)
    (place : ∃ conn ∈ t.connections.val, conn.link = .Free)
    (serves : ∀ conn ∈ t.connections.val, conn.link = .Free ∨
      ∃ key, conn.link = .Open key ∧ Serves r.settings t key conn.remote) :
    ∃ out r' t' x', resolver.Resolver.give mem r = ok (some out, r') ∧
      Acted mem r r' t t' slot x x' out := by
  obtain ⟨out, r', call, t', tables', shape'⟩ := give_returns lawful ⟨t, tables, shape⟩
  rcases give_ok lawful tables tables' shape call with
    ⟨_, _, _, at_, used, over, -⟩ | ⟨-, r₁, t₁, -, -, waits, keeps, now, gave⟩
  · obtain ⟨rfl, rfl⟩ := one.is at_ used
    rcases over with ended | ⟨-, over⟩
    · cases one.live.symm.trans ended
    · cases ok_inj (goes.symm.trans over)
  have one₁ : Alone r₁ t₁ slot x := by
    obtain ⟨_, at_, _, -, same, rfl⟩ := waits.held.at one.at_
    rw [same one.tcp] at at_
    refine ⟨waits.settings ▸ at_, one.live, one.tcp, fun other y apart at_ => ?_⟩
    obtain ⟨_, was, _, -, -, rfl⟩ := waits.held.back (waits.settings ▸ at_)
    have free := one.others other _ apart was
    exact free
  have next (x' : Held) (live : x'.row.state = .Live) (tcp : x'.row.tcp = true)
      (alone : OnlyAt r₁.settings t₁ t' slot x') : Alone r' t' slot x' := by
    refine ⟨keeps.settings ▸ alone.1, live, tcp, fun other y apart at_ => ?_⟩
    rw [keeps.settings, alone.2 other apart] at at_
    exact one₁.others other y apart at_
  have kept : Keeps r r' t t' := ⟨keeps.opened.trans waits.opened, keeps.settings.trans waits.settings,
    keeps.addresses.trans waits.addresses, keeps.ports.trans waits.ports⟩
  obtain ⟨conn, mem_, free⟩ := place
  cases out with
  | none =>
    obtain ⟨rfl, rests, -⟩ := gave
    have held : r'.draw = r.draw := waits.draw.resolve_right fun ⟨_, _, _, at_, live, shares⟩ => by
      obtain ⟨rfl, rfl⟩ := one.is at_ (by simp [live])
      exact alone (shares one.tcp)
    rcases rests slot x one₁.at_ one.live with early | none_ | ⟨-, ⟨k, s, chosen⟩, shut, why⟩
    · exact absurd (waits.now ▸ early) (Nat.not_lt.2 due)
    · exact absurd (held ▸ none_) draw
    · rw [waits.connections] at why
      rcases why with ⟨_, _, _, -, other, mem', -, _, link⟩ | full
      · rcases serves other mem' with link' | ⟨_, link', -⟩ <;> cases link.symm.trans link'
      · exact absurd free (full conn mem_).1
  | some out =>
  refine ⟨out, r', t', ?_⟩
  cases out with
  | Close key =>
    obtain ⟨-, -, -, other, mem', why⟩ := gave
    rw [waits.connections] at mem'
    rcases serves other mem' with link' | ⟨_, link', served⟩ <;>
      rcases why with link | ⟨link, -, unserved | ⟨full, -⟩⟩ <;> cases link.symm.trans link'
    · obtain ⟨_, _, at_, live, tcp, way⟩ := served
      obtain ⟨rfl, rfl⟩ := one.is at_ (by simp [live])
      exact absurd ⟨_, _, one₁.at_, live, tcp, way⟩ unserved
    · exact absurd free (full conn (waits.connections ▸ mem_))
  | Failed _ _ =>
    obtain ⟨_, _, _, at_, live, -, -, -, -, none_, -⟩ := gave
    obtain ⟨rfl, rfl⟩ := one₁.is at_ (by simp [live])
    obtain ⟨k, s, asks⟩ := asks
    exact absurd (waits.settings ▸ asks) (none_ k s)
  | Connect handle host remote =>
    obtain ⟨_, _, _, at_, live, -, changed, -, -, -, chosen, none_, ⟨conn, deadline, free, -, puts⟩,
      left, less, rfl⟩ := gave
    obtain ⟨rfl, rfl⟩ := one₁.is at_ (by simp [live])
    simp only [Unconnected, waits.settings, waits.connections] at chosen none_ puts
    exact ⟨_, call, tables', shape', kept, now.trans waits.now, next _ (by exact live)
      (by exact one.tcp) changed,
      .inl ⟨_, _, _, rfl, none_, chosen, ⟨conn, deadline, free, puts⟩, left, less, rfl⟩⟩
  | Query handle route id question opt =>
    obtain ⟨_, _, x', at_, live, -, changed, s, a, wait, ⟨-, sent, -, chosen, way⟩, -, rfl, -, -, -, -,
      did, -, conns⟩ := gave
    obtain ⟨rfl, rfl⟩ := one₁.is at_ (by simp [live])
    cases is_ : a.route with
    | Udp _ _ => rw [is_] at way; cases way.1.symm.trans one.tcp
    | Tcp key =>
    rw [is_] at way
    obtain ⟨-, rfl, open_, -⟩ := way
    have ⟨_, ⟨_, _, row⟩, _⟩ := did
    simp only [waits.settings, waits.connections, waits.now] at sent chosen open_ did conns
    exact ⟨x', is_ ▸ call, tables', shape', kept, now.trans waits.now,
      next _ (by rw [row]; exact live) (by rw [row]; exact one.tcp) changed,
      .inr ⟨s, a, key, sent, chosen, is_, open_, did, conns⟩⟩

/-- The resolver has a draw once the program gave it one. -/
theorem drawn (mem : resolver.Memory M L S T C R D P)
    (r : resolver.Resolver M L S T C R D P) (draw : Draw) : ∃ answer held,
    resolver.Resolver.take_above mem r (.Entropy draw) = ok (answer, { r with draw := some held }) := by
  cases held : r.draw with
  | none => exact ⟨.Consumed, draw, by simp only [resolver.Resolver.take_above, held]⟩
  | some own =>
    cases r
    cases held
    exact ⟨.Busy, own, by simp only [resolver.Resolver.take_above]⟩

/-- A connection that the program was asked for opens, with a key that is new. -/
theorem connected (lawful : MemoryLawful mem) (tables : TablesOf mem r t) (shape : Shape r t)
    {key : U64} {host : fictionet_core.addresses.Address}
    {remote : fictionet_core.addresses.Endpoint}
    (opening : ∃ conn ∈ t.connections.val, BeingOpened host remote conn)
    (new : ∀ conn ∈ t.connections.val, ¬ HasKey key conn) : ∃ r' t', TablesOf mem r' t' ∧
      Shape r' t' ∧ resolver.Resolver.take_above mem r (.Connected key host remote) =
        ok (.Consumed, r') := by
  obtain ⟨answer, r', call, t', tables', shape'⟩ :=
    take_above_returns lawful ⟨t, tables, shape⟩ (.Connected key host remote) nofun
  have run := call
  simp only [resolver.Resolver.take_above, tables.connections, bind_ok] at run
  obtain ⟨found, finds, run⟩ := bind_ok_inv run
  rcases with_key_ok finds with ⟨_, conn, rfl, at_, has⟩ | ⟨rfl, -⟩
  · exact absurd has (new conn (List.mem_of_getElem? at_))
  rcases opened_or_not_ok lawful tables run with ⟨-, -, none_⟩ | ⟨rfl, -⟩
  · obtain ⟨conn, mem_, is_⟩ := opening
    exact absurd is_ (none_ conn mem_)
  · exact ⟨r', t', tables', shape', call⟩

/-- Of two free places one gets the connection, and one stays free. -/
theorem opens {a b conn conn' : connections.ConnectionRow}
    {two three : List connections.ConnectionRow} {deadline key : U64}
    {host : fictionet_core.addresses.Address} {remote : fictionet_core.addresses.Endpoint}
    (free : a.link = .Free ∧ b.link = .Free)
    (puts : Puts [a, b] two conn { link := .Opening deadline, «local» := host, remote })
    (opening : BeingOpened host remote conn')
    (puts' : Puts two three conn' { conn' with link := .Open key }) :
    ∃ opened other, opened.link = .Open key ∧ opened.remote = remote ∧ other.link = .Free ∧
      ∀ conn, conn ∈ three ↔ conn = opened ∨ conn = other := by
  obtain ⟨i, at_, rfl⟩ := puts
  obtain ⟨j, at', rfl⟩ := puts'
  obtain ⟨⟨_, link⟩, -, is_⟩ := opening
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp at at_ at' <;> subst at'
  · exact ⟨{ link := .Open key, «local» := host, remote }, b, rfl, rfl, free.2, by simp⟩
  · cases free.2.symm.trans link
  · cases free.1.symm.trans link
  · exact ⟨{ link := .Open key, «local» := host, remote }, a, rfl, rfl, free.1, by simp [or_comm]⟩

/-- The clock changes no connection when none is being opened. -/
theorem timed_same {now : U64} {was after : List connections.ConnectionRow}
    (each : List.Forall₂ (Timed now) was after)
    (none_ : ∀ conn ∈ was, ∀ deadline, conn.link ≠ .Opening deadline) : after = was := by
  induction each with
  | nil => rfl
  | cons timed _ ih =>
    rw [ih fun conn mem => none_ conn (List.mem_cons_of_mem _ mem)]
    rcases timed with ⟨rfl, -⟩ | ⟨-, _, link, -⟩
    · rfl
    · exact absurd link (none_ _ List.mem_cons_self _)

/-- After its one query to a server the lookup can ask the other one, and only that. -/
theorem spent {set : resolver.Settings} {x x' : Held} {s₁ s₂ s : lookup.ServerRow}
    {a : lookup.Attempt} {wait : U64} (once : set.sends_per_server = 1#u32)
    (tcp : x.row.tcp = true) (servers : x.servers = [s₁, s₂])
    (fresh : ∀ s ∈ x.servers, s.removed = false ∧ s.tried = false ∧ s.tcp_sends.val = 0)
    (apart : (endpoints x.servers).Nodup) (apart' : (endpoints x'.servers).Nodup)
    (asked : x.servers[a.server.val]? = some s) (sent : x.Sent x' set.sends_per_server a wait) :
    (∀ k s', x'.Asks set k s' → s'.remote ≠ s.remote) ∧ ∃ k s', x'.Asks set k s' := by
  obtain ⟨-, ⟨_, -, row⟩, -, same, each⟩ := sent
  have asks : ∀ {k s'}, x'.Asks set k s' ↔ x'.servers[k.val]? = some s' ∧ s'.removed = false ∧
      s'.tcp_sends.val = 0 ∧ (s'.tried = true → ∀ other ∈ x'.servers,
        askable x'.row.tcp set.sends_per_server other = true → other.tried = true) := by
    intro k s'
    have tcp' : x'.row.tcp = true := by rw [row]; exact tcp
    have first : x'.row.preferred = none := by rw [row]
    rw [Held.Asks, next_iff apart', first]
    simp [askable, tcp', once, UScalar.lt_equiv, and_assoc]
  constructor
  · intro k s' chosen is_
    obtain ⟨at', -, unsent, -⟩ := asks.1 chosen
    have below := same ▸ (List.getElem?_eq_some_iff.1 at').1
    obtain ⟨_, _, _, _, now_, -, sends, -⟩ := each k.val _ (List.getElem?_eq_getElem below)
    cases at'.symm.trans now_
    dsimp only at unsent is_
    refine absurd ?_ (show k.val ≠ a.server.val by rintro here; simp [here, tcp] at sends; omega)
    refine (List.Nodup.getElem?_inj (by simpa [endpoints] using below) apart).1 ?_
    simp only [endpoints, List.getElem?_map, List.getElem?_eq_getElem below, asked, Option.map_some, is_]
  · obtain ⟨k, s₀, at_, other⟩ : ∃ (k : Usize) (s₀ : lookup.ServerRow),
        x.servers[k.val]? = some s₀ ∧ k.val ≠ a.server.val := by
      by_cases here : a.server.val = 0
      · exact ⟨1#usize, s₂, by simp [servers], by simp [here]⟩
      · exact ⟨0#usize, s₁, by simp [servers], by simpa using Ne.symm here⟩
    obtain ⟨removed, untried, unsent⟩ := fresh s₀ (List.mem_of_getElem? at_)
    obtain ⟨tried, _, _, tcp_, now_, -, sends, keeps⟩ := each k.val s₀ at_
    exact ⟨k, _, asks.2 ⟨now_, removed, by simpa [other, unsent] using sends, fun is_ =>
      nomatch untried.symm.trans (keeps other is_).1⟩⟩

end DnsResolver.Wrong
