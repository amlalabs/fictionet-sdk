import DnsEngine.Effect.Resolver.OutOfUse
import DnsEngine.Effect.Resolver.OverTcp
import DnsEngine.Top.Resolver.Choice

/-! # The ways a lookup acts over TCP -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' : resolver.Resolver M L S T C R D P} {t : Tables} {slot : Usize} {row : lookup.LookupRow}

/-- The lookup `x` can ask a server on an open connection, and that has a query already. -/
def Shared (set : resolver.Settings) (t : Tables) (x : Held) : Prop :=
  ∃ k s key, x.Asks set k s ∧ WayTo s.remote t.connections.val (.Open key) ∧
    ∃ slot y, t.held set slot = some y ∧ y.row.state = .Live ∧ ∃ a ∈ y.attempts, a.route = .Tcp key

/-- What `act_tcp` does for the lookup `row` at `slot`: it waits for a connection or a draw,
drops a draw whose ID is taken, sends a query on an open connection, or asks for a connection, or
for a place to open one. -/
inductive TcpWay (mem : resolver.Memory M L S T C R D P) (r : resolver.Resolver M L S T C R D P)
    (t : Tables) (slot : Usize) (row : lookup.LookupRow) :
    Option Output → resolver.Resolver M L S T C R D P → Prop
  | waits (why : r.draw = none ∨ Blocked r.settings t r.now
      ⟨row, t.serversOf r.settings slot row, t.attemptsOf r.settings slot row⟩) :
      TcpWay mem r t slot row none r
  | drops (shared : Shared r.settings t
      ⟨row, t.serversOf r.settings slot row, t.attemptsOf r.settings slot row⟩) :
      TcpWay mem r t slot row none { r with draw := none }
  | sends {r' : resolver.Resolver M L S T C R D P} {out : Output} (k : Usize)
      (s : lookup.ServerRow) (draw : Draw) (key : U64)
      (chosen : Next row (t.serversOf r.settings slot row) r.settings.sends_per_server k s)
      (holds : r.draw = some draw) (way : WayTo s.remote t.connections.val (.Open key))
      (free : resolver.Resolver.id_taken mem r key draw.id = ok false)
      (sent : resolver.Resolver.send mem r slot k (.Tcp key) draw r.settings.tcp_wait_ms =
        ok (out, r')) : TcpWay mem r t slot row (some out) r'
  | connects {r' : resolver.Resolver M L S T C R D P} {out : Output} (server place : Usize)
      (s : lookup.ServerRow)
      (chosen : Next row (t.serversOf r.settings slot row) r.settings.sends_per_server server s)
      (none_ : ∀ k s, Next row (t.serversOf r.settings slot row) r.settings.sends_per_server k s →
        WayTo s.remote t.connections.val .None)
      (free : ∃ conn, t.connections.val[place.val]? = some conn ∧ conn.link = .Free)
      (asks : resolver.Resolver.connect mem r slot server place = ok (out, r')) :
      TcpWay mem r t slot row (some out) r'
  | closes {r' : resolver.Resolver M L S T C R D P} (key : U64) (answer : Answer)
      (conn : connections.ConnectionRow) (member : conn ∈ t.connections.val)
      (link : conn.link = .Open key) (unused : ¬ InUse r.settings t r.now key conn.remote)
      (none_ : ∀ k s, Next row (t.serversOf r.settings slot row) r.settings.sends_per_server k s →
        WayTo s.remote t.connections.val .None)
      (full : ∀ other ∈ t.connections.val, other.link ≠ .Free)
      (closed : resolver.Resolver.closed mem r key .Free = ok (answer, r')) :
      TcpWay mem r t slot row (some (.Close key)) r'

/-- The loop of `act_tcp` over the servers from place `i` on. `opening` tells whether a connection
to one before is being opened. -/
private theorem act_tcp_loop_ok (tables : TablesOf mem r t)
    (apart : ∀ slot row, t.Going slot row → (endpoints (t.serversOf r.settings slot row)).Nodup)
    (tcp : row.tcp = true) {servers : Slice lookup.ServerRow}
    (is_ : servers.val = t.serversOf r.settings slot row) {over : Bool}
    (next : ∀ k : Usize, k.val < servers.val.length → ∃ b,
      lookup.is_next row servers k r.settings.sends_per_server over = ok b ∧
        (b = true ↔ ∃ s, Next row servers.val r.settings.sends_per_server k s))
    (first : ∃ k s, lookup.first_next row servers r.settings.sends_per_server over = ok (some k) ∧
      Next row servers.val r.settings.sends_per_server k s)
    {out : Option Output} (opening : Bool) (i : Usize)
    (shut : ∀ k s, k.val < i.val → Next row servers.val r.settings.sends_per_server k s →
      WayTo s.remote t.connections.val .None ∨
        opening = true ∧ WayTo s.remote t.connections.val .Opening)
    (opens : opening = true → ∃ k s, Next row servers.val r.settings.sends_per_server k s ∧
      WayTo s.remote t.connections.val .Opening)
    (run : resolver.Resolver.act_tcp_loop mem r.opened r.now r.draw r.oldest r.settings.servers
      r.settings.work r.settings.udp_reply_bytes r.settings.retry_least_ms
      r.settings.first_round_trip_ms r.settings.sends_per_server r.settings.tcp_wait_ms r.lookups
      r.servers r.attempts r.connections r.round_trips r.addresses r.ports slot over row
      r.settings.sends_per_server servers t.connections opening i = ok (out, r')) :
    TcpWay mem r t slot row out r' := by
  rw [resolver.Resolver.act_tcp_loop.eq_def] at run
  by_cases below : i.val < servers.val.length
  · obtain ⟨b, answer, iff⟩ := next i below
    simp only [show i < Slice.len servers by simpa using below, ↓reduceIte, answer, bind_ok,
      index_eq servers i below] at run
    have own : ∀ {k : Usize} {s}, k.val = i.val →
        Next row servers.val r.settings.sends_per_server k s → s = servers.val[i.val] :=
      fun same chosen => (Option.some.inj
        ((List.getElem?_eq_getElem below).symm.trans (same ▸ chosen.1))).symm
    have after (opening' : Bool) (more : opening = true → opening' = true)
        (here : ∀ s, Next row servers.val r.settings.sends_per_server i s →
          WayTo s.remote t.connections.val .None ∨
            opening' = true ∧ WayTo s.remote t.connections.val .Opening)
        (opens : opening' = true → ∃ k s, Next row servers.val r.settings.sends_per_server k s ∧
          WayTo s.remote t.connections.val .Opening) (run : (do
        let i' ← i + 1#usize
        resolver.Resolver.act_tcp_loop mem r.opened r.now r.draw r.oldest r.settings.servers
          r.settings.work r.settings.udp_reply_bytes r.settings.retry_least_ms
          r.settings.first_round_trip_ms r.settings.sends_per_server r.settings.tcp_wait_ms
          r.lookups r.servers r.attempts r.connections r.round_trips r.addresses r.ports slot over
          row r.settings.sends_per_server servers t.connections opening' i') = ok (out, r')) :
        TcpWay mem r t slot row out r' := by
      obtain ⟨i', step, run⟩ := bind_ok_inv run
      have step : i'.val = i.val + 1 := by simpa using add_val step
      refine act_tcp_loop_ok tables apart tcp is_ next first opening' i' (fun k s low chosen => ?_)
        opens run
      rcases Nat.lt_or_eq_of_le (show k.val ≤ i.val by omega) with low | same
      · exact (shut k s low chosen).imp_right (.imp_left more)
      · exact here s (UScalar.eq_of_val_eq same ▸ chosen)
    cases b with
    | false => exact after _ id (fun s chosen => nomatch iff.2 ⟨s, chosen⟩) opens run
    | true =>
    obtain ⟨s, chosen⟩ := iff.1 rfl
    obtain ⟨way, ways, run⟩ := bind_ok_inv run
    have way_ := way_to_ok _ (by simp [WayTo]) (by simp) ways
    rw [← own rfl chosen] at way_
    have alone : ∀ s', Next row servers.val r.settings.sends_per_server i s' → s' = s :=
      fun s' chosen' => (own rfl chosen').trans (own rfl chosen).symm
    cases way with
    | Opening =>
      exact after true (fun _ => rfl) (fun s' chosen' => .inr ⟨rfl, alone s' chosen' ▸ way_⟩)
        (fun _ => ⟨i, s, chosen, way_⟩) run
    | None => exact after _ id (fun s' chosen' => .inl (alone s' chosen' ▸ way_)) opens run
    | Open key =>
    cases drawn : r.draw with
    | none =>
      simp only [drawn] at run
      cases ok_inj run
      rw [← drawn]
      exact .waits (.inl drawn)
    | some draw =>
    simp only [drawn] at run
    rw [← drawn] at run
    obtain ⟨taken, takes, run⟩ := bind_ok_inv run
    cases taken with
    | true =>
      cases ok_inj run
      obtain ⟨other, row', going, a, flies, on, -⟩ := (id_taken_ok tables takes).1 rfl
      exact .drops ⟨i, s, key, is_ ▸ chosen, way_, other, _, going.held, going.2, a, flies,
        on⟩
    | false =>
      obtain ⟨_, sends, run⟩ := bind_ok_inv run
      cases ok_inj run
      exact .sends i s draw key (is_ ▸ chosen) drawn way_ takes sends
  · simp only [show ¬ i < Slice.len servers by simpa using below, ↓reduceIte] at run
    have shut : ∀ k s, Next row servers.val r.settings.sends_per_server k s →
        WayTo s.remote t.connections.val .None ∨
          opening = true ∧ WayTo s.remote t.connections.val .Opening := fun k s chosen =>
      shut k s (by have := (List.getElem?_eq_some_iff.1 chosen.1).1; omega) chosen
    rw [is_] at shut opens
    have asks : ∃ k s, Next row (t.serversOf r.settings slot row) r.settings.sends_per_server k s :=
      let ⟨k, s, _, chosen⟩ := first
      ⟨k, s, is_ ▸ chosen⟩
    cases opening with
    | true =>
      cases ok_inj run
      exact .waits (.inr ⟨tcp, asks, fun k s chosen => (shut k s chosen).elim (⟨_, ·, nofun⟩)
        (⟨_, ·.2, nofun⟩), .inl (opens rfl)⟩)
    | false =>
    have none_ := fun k s chosen => (shut k s chosen).resolve_right (nomatch ·.1)
    obtain ⟨server, s, firsts, chosen⟩ := first
    simp only [firsts, Bool.false_eq_true, ↓reduceIte, bind_ok] at run
    obtain ⟨place, frees, run⟩ := bind_ok_inv run
    obtain ⟨place, conn, rfl, at_, link⟩ | ⟨rfl, full⟩ := free_ok frees
    · obtain ⟨_, asks, run⟩ := bind_ok_inv run
      cases ok_inj run
      exact .connects server place s (is_ ▸ chosen) none_ ⟨conn, at_, link⟩ asks
    obtain ⟨key, unused, run⟩ := bind_ok_inv run
    have unused := out_of_use_ok (r := r) tables apart unused
    cases key with
    | none =>
      cases ok_inj run
      exact .waits (.inr ⟨tcp, asks, fun k s chosen => ⟨_, none_ k s chosen, nofun⟩,
        .inr fun conn member => ⟨full conn member, unused conn member⟩⟩)
    | some key =>
      obtain ⟨_, closed, run⟩ := bind_ok_inv run
      cases ok_inj run
      obtain ⟨conn, member, link, unused⟩ := unused
      exact .closes key _ conn member link unused none_ full closed
termination_by servers.val.length - i.val
decreasing_by omega

/-- `act_tcp` goes one of these ways. -/
theorem tcp_ways (tables : TablesOf mem r t) (at_ : t.lookups.val[slot.val]? = some row)
    (apart : ∀ slot row, t.Going slot row → (endpoints (t.serversOf r.settings slot row)).Nodup)
    (live : row.state = .Live) (tcp : row.tcp = true) {servers : Slice lookup.ServerRow} {over : Bool}
    (gives : resolver.Resolver.servers_of mem r slot = ok servers)
    (round : lookup.round_over servers row.tcp r.settings.sends_per_server = ok over)
    (some_ : ∃ k s, Next row (t.serversOf r.settings slot row) r.settings.sends_per_server k s)
    {out : Option Output} (run : resolver.Resolver.act_tcp mem r slot over = ok (out, r')) :
    TcpWay mem r t slot row out r' := by
  have is_ := servers_of_val tables at_ gives
  have own := is_ ▸ apart slot row ⟨at_, live⟩
  obtain ⟨_, first, _, round', firsts, -, first_, -⟩ :=
    next_rfc row servers r.settings.sends_per_server r.now own
  cases ok_inj (round.symm.trans round')
  simp only [resolver.Resolver.act_tcp, tables.lookups, tables.connections,
    (slice_index_iff _ _ _).2 at_, gives, bind_ok] at run
  refine act_tcp_loop_ok tables apart tcp is_
    (next_ok row servers r.settings.sends_per_server own round) ?_ false 0#usize (by simp) nofun run
  cases first with
  | none => obtain ⟨k, s, chosen⟩ := some_; exact absurd (is_ ▸ chosen) (first_ k s)
  | some k => obtain ⟨s, chosen⟩ := first_; exact ⟨k, s, firsts, chosen⟩

end DnsResolver
