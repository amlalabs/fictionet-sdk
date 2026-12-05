import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.L3Loop

/-! # `Dns::tcp_route`, the one place proofs read it

`tcp_route slot all_in id` picks the server and open connection the next
TCP query of the lookup in slot `slot`, with ID `id`, goes on: the first of
the lookup's servers that is next in turn (`lookup::is_next`) and has an
open connection fresh for `id` (`Dns::tcp_connection`), or `none`.
`tcp_route_effect` states a run as `TcpRouteRun`; this file is the only
proof that unfolds `tick.Dns.tcp_route` or its loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Tick

variable {L S A C Q P X : Usize}

/-- Server `j` of the lookup row `row` is passed over: past the server table,
not next in turn, or without a connection. -/
inductive TcpRouteSkip (s : Dns L S A C Q P X) (row : Pending S A) (all_in : Bool) (id : U16)
    (j : Usize) : Prop
  | far (past : ¬ j.val < S.val)
  | notNext (next : lookup.is_next row j s.config.retry_limit all_in = ok false)
  | noConnection {remote : Endpoint}
      (next : lookup.is_next row j s.config.retry_limit all_in = ok true)
      (toward : Array.index_usize row.request.servers j = ok remote)
      (conn : tick.Dns.tcp_connection s remote id = ok none)

/-- Server `j` is taken, on the connection with key `key`. -/
private inductive TcpRouteHit (s : Dns L S A C Q P X) (row : Pending S A) (all_in : Bool)
    (id : U16) : Usize → Option (Usize × U64) → Prop
  | mk {j : Usize} {remote : Endpoint} {key : U64}
      (next : lookup.is_next row j s.config.retry_limit all_in = ok true)
      (toward : Array.index_usize row.request.servers j = ok remote)
      (conn : tick.Dns.tcp_connection s remote id = ok (some key)) :
      TcpRouteHit s row all_in id j (some (j, key))

/-- What a run of `tcp_route` answered. -/
inductive TcpRouteRun (s : Dns L S A C Q P X) (slot : Usize) (all_in : Bool) (id : U16) :
    Option (Usize × U64) → Prop
  /-- Server `i` is the first next server with a connection. -/
  | found {row : Pending S A} {n i : Usize} {remote : Endpoint} {key : U64}
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (count : lookup.server_count row.request = ok n) (below : i.val < n.val)
      (next : lookup.is_next row i s.config.retry_limit all_in = ok true)
      (toward : Array.index_usize row.request.servers i = ok remote)
      (conn : tick.Dns.tcp_connection s remote id = ok (some key))
      (before : ∀ j : Usize, j.val < i.val → TcpRouteSkip s row all_in id j) :
      TcpRouteRun s slot all_in id (some (i, key))
  /-- Every server is passed over. -/
  | none {row : Pending S A} {n : Usize}
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (count : lookup.server_count row.request = ok n)
      (all : ∀ j : Usize, j.val < n.val → TcpRouteSkip s row all_in id j) :
      TcpRouteRun s slot all_in id none

private theorem tcp_route_loop_iff (s : Dns L S A C Q P X) (slot : Usize) (row : Pending S A)
    (read : Array.index_usize s.lookups.rows slot = ok row) (all_in : Bool) (id : U16)
    (n start : Usize) (r : Option (Usize × U64)) :
    tick.Dns.tcp_route_loop s.now s.connection_count s.opening_count s.client_credits s.draw
        s.server_idle s.output s.config.work_limit s.config.max_retained s.config.max_lookups
        s.config.udp_receive s.config.udp_minimum s.config.no_history s.config.retry_limit
        s.config.tcp_wait s.config.server_idle s.config.sources s.config.source_count
        s.config.excluded s.config.excluded_count s.config.unicast s.config.unicast_count
        s.lookups.rows s.lookups.order s.lookups.count s.rtts s.connections s.opening slot all_in
        id s.config.retry_limit n start = ok r ↔
      LoopFirst n (TcpRouteSkip s row all_in id) (TcpRouteHit s row all_in id) none start r := by
  apply loopSearch_iff (fun i => tick.Dns.tcp_route_loop s.now s.connection_count
    s.opening_count s.client_credits s.draw s.server_idle s.output s.config.work_limit
    s.config.max_retained s.config.max_lookups s.config.udp_receive s.config.udp_minimum
    s.config.no_history s.config.retry_limit s.config.tcp_wait s.config.server_idle
    s.config.sources s.config.source_count s.config.excluded s.config.excluded_count
    s.config.unicast s.config.unicast_count s.lookups.rows s.lookups.order s.lookups.count
    s.rtts s.connections s.opening slot all_in id s.config.retry_limit n i)
  · intro i r hge
    have hn : ¬ i < n := by scalar_tac
    conv_lhs => unfold tick.Dns.tcp_route_loop
    simp only [hn, ↓reduceIte]
    exact ⟨fun h => (ok_inj h).symm, fun h => by rw [h]⟩
  · intro i i1 r hlt inc
    have hl : i < n := by scalar_tac
    conv_lhs => unfold tick.Dns.tcp_route_loop
    simp only [hl, ↓reduceIte]
    by_cases hS : i < S
    · simp only [hS, ↓reduceIte, read, bind_ok]
      constructor
      · intro h
        obtain ⟨b, hb, h⟩ := bind_ok_inv h
        cases b with
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨remote, toward, h⟩ := bind_ok_inv h
          obtain ⟨o2, ho2, h⟩ := bind_ok_inv h
          cases o2 with
          | none =>
            simp only [inc, bind_ok] at h
            exact Or.inr ⟨.noConnection hb toward ho2, h⟩
          | some key =>
            simp only at h
            rw [← ok_inj h]
            exact Or.inl (.mk hb toward ho2)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, inc, bind_ok] at h
          exact Or.inr ⟨.notNext hb, h⟩
      · rintro (hit | ⟨sk, h⟩)
        · cases hit with
          | mk next toward conn =>
            rw [next, bind_ok]
            simp only [↓reduceIte, toward, bind_ok]
            rw [conn, bind_ok]
        · cases sk with
          | far past => exact absurd (by scalar_tac) past
          | notNext next =>
            rw [next, bind_ok]
            simp only [Bool.false_eq_true, ↓reduceIte, inc, bind_ok]
            exact h
          | noConnection next toward conn =>
            rw [next, bind_ok]
            simp only [↓reduceIte, toward, bind_ok]
            rw [conn, bind_ok]
            simp only [inc, bind_ok]
            exact h
    · simp only [hS, ↓reduceIte, inc, bind_ok]
      constructor
      · intro h; exact Or.inr ⟨.far (by scalar_tac), h⟩
      · rintro (hit | ⟨-, h⟩)
        · cases hit with
          | mk _ toward => exact absurd (by have := loopIndex_lt toward; scalar_tac) hS
        · exact h

private theorem run_of_tcp_route {s : Dns L S A C Q P X} {slot : Usize} {all_in : Bool}
    {id : U16} {r : Option (Usize × U64)}
    (h : tick.Dns.tcp_route s slot all_in id = ok r) : TcpRouteRun s slot all_in id r := by
  unfold tick.Dns.tcp_route at h
  obtain ⟨row, read, h⟩ := bind_ok_inv h
  obtain ⟨n, count, h⟩ := bind_ok_inv h
  rw [tcp_route_loop_iff s slot row read] at h
  cases h with
  | hit _ below before hit =>
    cases hit with
    | mk next toward conn =>
      exact .found read count below next toward conn (fun j hj => before j (Nat.zero_le _) hj)
  | none all => exact .none read count (fun j hj => all j (Nat.zero_le _) hj)

private theorem tcp_route_of_run {s : Dns L S A C Q P X} {slot : Usize} {all_in : Bool}
    {id : U16} {r : Option (Usize × U64)}
    (run : TcpRouteRun s slot all_in id r) : tick.Dns.tcp_route s slot all_in id = ok r := by
  unfold tick.Dns.tcp_route
  cases run with
  | found read count below next toward conn before =>
    simp only [read, count, bind_ok]
    rw [tcp_route_loop_iff s slot _ read]
    exact .hit (Nat.zero_le _) below (fun j _ hj => before j hj) (.mk next toward conn)
  | none read count all =>
    simp only [read, count, bind_ok]
    rw [tcp_route_loop_iff s slot _ read]
    exact .none (fun j _ hj => all j hj)

/-- The effect lemma of `Dns::tcp_route`. -/
theorem tcp_route_effect (s : Dns L S A C Q P X) (slot : Usize) (all_in : Bool) (id : U16)
    (r : Option (Usize × U64)) :
    tick.Dns.tcp_route s slot all_in id = ok r ↔ TcpRouteRun s slot all_in id r :=
  ⟨run_of_tcp_route, tcp_route_of_run⟩

end DnsEffect.Tick
