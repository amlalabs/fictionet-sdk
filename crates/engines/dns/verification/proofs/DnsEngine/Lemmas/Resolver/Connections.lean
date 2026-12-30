import CoreProofs.Lemmas.AddressSame
import DnsEngine.Effect.Resolver.Slots
import DnsEngine.Effect.Route.IsTcp
import DnsEngine.Top.Resolver.Choice

/-! # Which lookups a connection serves

What `serves` and `in_use` answer, in the words of the statements: `serves` asks
whether a lookup wants the connection at all, `in_use` whether one needs it now. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P} {t : Tables}

/-- `can_ask`: `Next` allows a server at `remote`. -/
theorem can_ask_ok {row : lookup.LookupRow} {servers : Slice lookup.ServerRow}
    {remote : fictionet_core.addresses.Endpoint} {sends : U32} {over r : Bool}
    (next : ∀ k : Usize, k.val < servers.val.length →
      ∃ r, lookup.is_next row servers k sends over = ok r ∧
        (r = true ↔ ∃ s, Next row servers.val sends k s))
    (run : lookup.can_ask row servers remote sends over = ok r) :
    r = true ↔ ∃ k s, Next row servers.val sends k s ∧ s.remote = remote := by
  rw [any_row (rows := servers) (loop := lookup.can_ask_loop row servers remote sends over)
    (Fits := fun k s => Next row servers.val sends k s ∧ s.remote = remote)
    (fun i below r run => ?_) (fun i r past run => ?_) run]
  · exact exists₂_congr fun k s => ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩
  · obtain ⟨b, answer, iff⟩ := next i below
    rw [lookup.can_ask_loop.eq_def] at run
    simp only [show i < Slice.len servers by simpa using below, ↓reduceIte, answer, bind_ok,
      index_eq servers i below, AddressSame.endpoint_eq] at run
    refine turn_ok ?_ run
    rw [Bool.and_eq_true, iff, decide_eq_true_iff]
    refine and_congr_left fun _ => ⟨fun ⟨s, is_⟩ => ?_, fun is_ => ⟨_, is_⟩⟩
    exact Option.some.inj ((List.getElem?_eq_getElem below).symm.trans is_.1) ▸ is_
  · rw [lookup.can_ask_loop.eq_def] at run
    simpa [past, eq_comm] using run

/-- `waits`: a query on the connection is still inside its wait. -/
theorem waits_ok {attempts : Slice lookup.Attempt} {key now wait : U64} {r : Bool}
    (run : lookup.waits attempts key now wait = ok r) :
    r = true ↔ ∃ a ∈ attempts.val, a.route = .Tcp key ∧ now.val < a.sent.val + wait.val := by
  rw [← exists_mem]
  refine any_row (rows := attempts) (loop := lookup.waits_loop attempts key now wait)
    (Fits := fun _ (a : lookup.Attempt) => a.route = .Tcp key ∧ now.val < a.sent.val + wait.val)
    (fun i below r run => ?_) (fun i r past run => ?_) run
  · rw [lookup.waits_loop.eq_def] at run
    simp only [show i < Slice.len attempts by simpa using below, ↓reduceIte, bind_ok,
      index_eq attempts i below, route_is_tcp_eq] at run
    obtain ⟨gone, minus, run⟩ := bind_ok_inv run
    have := sub_val minus
    refine turn_ok ?_ run
    rw [Bool.and_eq_true, routeIsTcp_iff, decide_eq_true_iff, UScalar.lt_equiv]
    exact and_congr_right fun _ => by omega
  · rw [lookup.waits_loop.eq_def] at run
    simpa [past, eq_comm] using run

/-- `on_connection`: a query is on the connection. -/
theorem on_connection_ok {attempts : Slice lookup.Attempt} {key : U64} {r : Bool}
    (run : lookup.on_connection attempts key = ok r) :
    r = true ↔ ∃ a ∈ attempts.val, a.route = .Tcp key := by
  rw [← exists_mem]
  refine any_row (rows := attempts) (loop := lookup.on_connection_loop attempts key)
    (Fits := fun _ (a : lookup.Attempt) => a.route = .Tcp key)
    (fun i below r run => ?_) (fun i r past run => ?_) run
  · rw [lookup.on_connection_loop.eq_def] at run
    simp only [show i < Slice.len attempts by simpa using below, ↓reduceIte, bind_ok,
      index_eq attempts i below, route_is_tcp_eq] at run
    exact turn_ok (routeIsTcp_iff _ _) run
  · rw [lookup.on_connection_loop.eq_def] at run
    simpa [past, eq_comm] using run

/-- `has_server`: a server at `remote` did not fail. -/
theorem has_server_ok {servers : Slice lookup.ServerRow}
    {remote : fictionet_core.addresses.Endpoint} {r : Bool}
    (run : lookup.has_server servers remote = ok r) :
    r = true ↔ ∃ s ∈ servers.val, s.removed = false ∧ s.remote = remote := by
  rw [← exists_mem]
  refine any_row (rows := servers) (loop := lookup.has_server_loop servers remote)
    (Fits := fun _ (s : lookup.ServerRow) => s.removed = false ∧ s.remote = remote)
    (fun i below r run => ?_) (fun i r past run => ?_) run
  · rw [lookup.has_server_loop.eq_def] at run
    simp only [show i < Slice.len servers by simpa using below, ↓reduceIte, bind_ok,
      index_eq servers i below, AddressSame.endpoint_eq] at run
    exact turn_ok (by simp) run
  · rw [lookup.has_server_loop.eq_def] at run
    simpa [past, eq_comm] using run

/-- `serves`: a lookup over TCP can still ask the server, or has a query on the
connection. -/
theorem serves_ok (tables : TablesOf mem r t) {key : U64}
    {remote : fictionet_core.addresses.Endpoint} {b : Bool}
    (run : resolver.Resolver.serves mem r key remote = ok b) :
    b = true ↔ ∃ slot row, t.Going slot row ∧ row.tcp = true ∧
      ((∃ s ∈ t.serversOf r.settings slot row, s.removed = false ∧ s.remote = remote) ∨
        ∃ a ∈ t.attemptsOf r.settings slot row, a.route = .Tcp key) := by
  simp only [resolver.Resolver.serves, tables.lookups, bind_ok] at run
  simp only [Tables.Going, and_assoc]
  refine any_row (rows := t.lookups)
    (loop := resolver.Resolver.serves_loop mem r.opened r.now r.draw r.oldest r.settings
      r.lookups r.servers r.attempts r.connections r.round_trips r.addresses r.ports key remote
      t.lookups)
    (Fits := fun slot row => row.state = .Live ∧ row.tcp = true ∧
      ((∃ s ∈ t.serversOf r.settings slot row, s.removed = false ∧ s.remote = remote) ∨
        ∃ a ∈ t.attemptsOf r.settings slot row, a.route = .Tcp key))
    (fun i below b run => ?_) (fun i b past run => ?_) run
  · rw [resolver.Resolver.serves_loop.eq_def] at run
    simp only [show i < Slice.len t.lookups by simpa using below, ↓reduceIte, bind_ok,
      index_eq t.lookups i below] at run
    have at_ := List.getElem?_eq_getElem below
    generalize t.lookups.val[i.val] = row at run at_ ⊢
    cases state : row.state <;> cases tcp : row.tcp <;>
      simp only [state, tcp, bind_ok, Bool.and_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte] at run
    case Live.true =>
      obtain ⟨servers, gives, run⟩ := bind_ok_inv run
      obtain ⟨has, asks, run⟩ := bind_ok_inv run
      obtain ⟨attempts, gives', run⟩ := bind_ok_inv run
      obtain ⟨on, flies, run⟩ := bind_ok_inv run
      refine turn_ok ?_ run
      rw [Bool.or_eq_true, has_server_ok asks, on_connection_ok flies,
        servers_of_val (r := r) tables at_ gives, attempts_of_val (r := r) tables at_ gives']
      simp
    all_goals exact .inr ⟨by simp, bind_ok_inv run⟩
  · rw [resolver.Resolver.serves_loop.eq_def] at run
    simpa [past, eq_comm] using run

/-- `in_use`: a lookup over TCP can ask the server next, or a query of it on the
connection is still inside its wait. -/
theorem in_use_ok (tables : TablesOf mem r t)
    (apart : ∀ slot row, t.Going slot row → (endpoints (t.serversOf r.settings slot row)).Nodup)
    {key : U64} {remote : fictionet_core.addresses.Endpoint} {b : Bool}
    (run : resolver.Resolver.in_use mem r key remote = ok b) :
    b = true ↔ ∃ slot row, t.Going slot row ∧ row.tcp = true ∧
      ((∃ k s, Next row (t.serversOf r.settings slot row) r.settings.sends_per_server k s ∧
          s.remote = remote) ∨
        ∃ a ∈ t.attemptsOf r.settings slot row, a.route = .Tcp key ∧
          r.now.val < a.sent.val + r.settings.tcp_wait_ms.val) := by
  simp only [resolver.Resolver.in_use, tables.lookups, bind_ok] at run
  simp only [Tables.Going, and_assoc]
  refine any_row (rows := t.lookups)
    (loop := resolver.Resolver.in_use_loop mem r.opened r.now r.draw r.oldest r.settings.servers
      r.settings.work r.settings.udp_reply_bytes r.settings.retry_least_ms
      r.settings.first_round_trip_ms r.settings.sends_per_server r.settings.tcp_wait_ms r.lookups
      r.servers r.attempts r.connections r.round_trips r.addresses r.ports key remote t.lookups
      r.settings.sends_per_server r.settings.tcp_wait_ms)
    (Fits := fun slot row => row.state = .Live ∧ row.tcp = true ∧
      ((∃ k s, Next row (t.serversOf r.settings slot row) r.settings.sends_per_server k s ∧
          s.remote = remote) ∨
        ∃ a ∈ t.attemptsOf r.settings slot row, a.route = .Tcp key ∧
          r.now.val < a.sent.val + r.settings.tcp_wait_ms.val))
    (fun i below b run => ?_) (fun i b past run => ?_) run
  · rw [resolver.Resolver.in_use_loop.eq_def] at run
    simp only [show i < Slice.len t.lookups by simpa using below, ↓reduceIte, bind_ok,
      index_eq t.lookups i below] at run
    have at_ := List.getElem?_eq_getElem below
    generalize t.lookups.val[i.val] = row at run at_ ⊢
    cases state : row.state <;> cases tcp : row.tcp <;>
      simp only [state, tcp, bind_ok, Bool.and_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte] at run
    case Live.true =>
      obtain ⟨servers, gives, run⟩ := bind_ok_inv run
      obtain ⟨over, round, run⟩ := bind_ok_inv run
      obtain ⟨can, asks, run⟩ := bind_ok_inv run
      obtain ⟨attempts, gives', run⟩ := bind_ok_inv run
      obtain ⟨wait, waits, run⟩ := bind_ok_inv run
      have is_ := servers_of_val (r := r) tables at_ gives
      have next := next_ok row servers r.settings.sends_per_server
        (is_ ▸ apart i row ⟨at_, state⟩) (tcp ▸ round)
      rw [show ({ row with state := .Live, tcp := true } : lookup.LookupRow) = row by
        rw [← state, ← tcp]] at asks
      refine turn_ok ?_ run
      rw [Bool.or_eq_true, can_ask_ok next asks, waits_ok waits, is_,
        attempts_of_val (r := r) tables at_ gives']
      simp
    all_goals exact .inr ⟨by simp, bind_ok_inv run⟩
  · rw [resolver.Resolver.in_use_loop.eq_def] at run
    simpa [past, eq_comm] using run

end DnsResolver
