import DnsEngine.Effect.Resolver.OverTcp
import DnsEngine.Top.Resolver.Choice

/-! # The ways a lookup acts over TCP -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' : resolver.Resolver M L S T C R D P} {t : Tables} {slot : Usize} {row : lookup.LookupRow}

/-- What `act_tcp` does for the lookup `row` at `slot`: it waits for a connection or a draw,
drops a draw whose ID is taken, sends a query on an open connection, or asks for a place to
open one and for the connection. -/
inductive TcpWay (mem : resolver.Memory M L S T C R D P) (r : resolver.Resolver M L S T C R D P)
    (t : Tables) (slot : Usize) (row : lookup.LookupRow) :
    Option Output → resolver.Resolver M L S T C R D P → Prop
  | waits : TcpWay mem r t slot row none r
  | drops : TcpWay mem r t slot row none { r with draw := none }
  | sends {r' : resolver.Resolver M L S T C R D P} {out : Output} (k : Usize)
      (s : lookup.ServerRow) (draw : Draw) (key : U64) (conn : connections.ConnectionRow)
      (chosen : Next row (t.serversOf r.settings slot row) r.settings.sends_per_server k s)
      (holds : r.draw = some draw) (member : conn ∈ t.connections.val)
      (link : conn.link = .Open key) (remote : conn.remote = s.remote)
      (free : resolver.Resolver.id_taken mem r key draw.id = ok false)
      (sent : resolver.Resolver.send mem r slot k (.Tcp key) draw r.settings.tcp_wait_ms =
        ok (out, r')) : TcpWay mem r t slot row (some out) r'
  | connects {r' : resolver.Resolver M L S T C R D P} {out : Output} (server place : Usize)
      (asks : resolver.Resolver.connect mem r slot server place = ok (out, r')) :
      TcpWay mem r t slot row (some out) r'
  | closes {r' : resolver.Resolver M L S T C R D P} (key : U64) (answer : Answer)
      (closed : resolver.Resolver.closed mem r key .Free = ok (answer, r')) :
      TcpWay mem r t slot row (some (.Close key)) r'

/-- The loop of `act_tcp` over the servers from place `i` on. -/
private theorem act_tcp_loop_ok {servers : Slice lookup.ServerRow}
    (is_ : servers.val = t.serversOf r.settings slot row) {over : Bool}
    (next : ∀ k : Usize, k.val < servers.val.length → ∃ b,
      lookup.is_next row servers k r.settings.sends_per_server over = ok b ∧
        (b = true ↔ ∃ s, Next row servers.val r.settings.sends_per_server k s))
    {out : Option Output} (opening : Bool) (i : Usize)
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
    have after (opening : Bool) (run : (do
        let i' ← i + 1#usize
        resolver.Resolver.act_tcp_loop mem r.opened r.now r.draw r.oldest r.settings.servers
          r.settings.work r.settings.udp_reply_bytes r.settings.retry_least_ms
          r.settings.first_round_trip_ms r.settings.sends_per_server r.settings.tcp_wait_ms
          r.lookups r.servers r.attempts r.connections r.round_trips r.addresses r.ports slot over
          row r.settings.sends_per_server servers t.connections opening i') = ok (out, r')) :
        TcpWay mem r t slot row out r' := by
      obtain ⟨i', step, run⟩ := bind_ok_inv run
      have step : i'.val = i.val + 1 := by simpa using add_val step
      exact act_tcp_loop_ok is_ next opening i' run
    cases b with
    | false => exact after _ run
    | true =>
    obtain ⟨way, ways, run⟩ := bind_ok_inv run
    cases way with
    | Opening | None => exact after _ run
    | Open key =>
    obtain ⟨conn, member, link, remote⟩ := way_to_ok _ (by simp) ways
    cases drawn : r.draw with
    | none =>
      simp only [drawn] at run
      cases ok_inj run
      rw [← drawn]
      exact .waits
    | some draw =>
    simp only [drawn] at run
    rw [← drawn] at run
    obtain ⟨taken, takes, run⟩ := bind_ok_inv run
    cases taken with
    | true => cases ok_inj run; exact .drops
    | false =>
      obtain ⟨_, sends, run⟩ := bind_ok_inv run
      cases ok_inj run
      obtain ⟨s, chosen⟩ := iff.1 rfl
      obtain rfl := Option.some.inj ((List.getElem?_eq_getElem below).symm.trans chosen.1)
      exact .sends i _ draw key conn (is_ ▸ chosen) drawn member link remote takes sends
  · simp only [show ¬ i < Slice.len servers by simpa using below, ↓reduceIte] at run
    split at run
    · cases ok_inj run; exact .waits
    obtain ⟨first, -, run⟩ := bind_ok_inv run
    cases first with
    | none => cases ok_inj run; exact .waits
    | some server =>
    obtain ⟨place, -, run⟩ := bind_ok_inv run
    cases place with
    | some place =>
      obtain ⟨_, asks, run⟩ := bind_ok_inv run
      cases ok_inj run
      exact .connects server place asks
    | none =>
    obtain ⟨key, -, run⟩ := bind_ok_inv run
    cases key with
    | none => cases ok_inj run; exact .waits
    | some key =>
      obtain ⟨_, closed, run⟩ := bind_ok_inv run
      cases ok_inj run
      exact .closes key _ closed
termination_by servers.val.length - i.val
decreasing_by omega

/-- `act_tcp` goes one of these ways. -/
theorem tcp_ways (tables : TablesOf mem r t) (at_ : t.lookups.val[slot.val]? = some row)
    (apart : (endpoints (t.serversOf r.settings slot row)).Nodup)
    {servers : Slice lookup.ServerRow} {over : Bool}
    (gives : resolver.Resolver.servers_of mem r slot = ok servers)
    (round : lookup.round_over servers row.tcp r.settings.sends_per_server = ok over)
    {out : Option Output} (run : resolver.Resolver.act_tcp mem r slot over = ok (out, r')) :
    TcpWay mem r t slot row out r' := by
  have is_ := servers_of_val tables at_ gives
  simp only [resolver.Resolver.act_tcp, tables.lookups, tables.connections,
    (slice_index_iff _ _ _).2 at_, gives, bind_ok] at run
  exact act_tcp_loop_ok is_ (next_ok row servers r.settings.sends_per_server (is_ ▸ apart) round)
    _ _ run

end DnsResolver
