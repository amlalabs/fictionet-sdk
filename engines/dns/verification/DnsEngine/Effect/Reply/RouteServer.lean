import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::route_server`, the one place proofs read it

`route_server` is the server of the lookup in slot `slot` that a reply on
`route` came from (`server_at`): the remote end of a UDP route, or of the
live connection a TCP route names (`connection_remote`); with no such
connection, the server count. `route_server_effect` states a run as
`RouteServerRun`, one constructor per outcome; it is the only proof that
unfolds `reply.Dns.route_server`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Reply

variable {L S A C Q P X : Usize}

/-- What a run of `route_server` answered. -/
inductive RouteServerRun (s : Dns L S A C Q P X) (slot : Usize) : Route → Usize → Prop
  | udp {l remote : Endpoint} {p : Pending S A} {k : Usize}
      (read : Array.index_usize s.lookups.rows slot = ok p)
      (server : reply.server_at p remote = ok k) :
      RouteServerRun s slot (.Udp l remote) k
  | tcp {key : U64} {remote : Endpoint} {p : Pending S A} {k : Usize}
      (read : Array.index_usize s.lookups.rows slot = ok p)
      (conn : reply.connection_remote s.connections s.connection_count key = ok (some remote))
      (server : reply.server_at p remote = ok k) :
      RouteServerRun s slot (.Tcp key) k
  | closed {key : U64} {p : Pending S A} {k : Usize}
      (read : Array.index_usize s.lookups.rows slot = ok p)
      (conn : reply.connection_remote s.connections s.connection_count key = ok none)
      (count : lookup.server_count p.request = ok k) :
      RouteServerRun s slot (.Tcp key) k

private theorem route_server_of_run {s : Dns L S A C Q P X} {slot : Usize} {route : Route}
    {k : Usize} (run : RouteServerRun s slot route k) :
    reply.Dns.route_server s slot route = ok k := by
  cases run with
  | udp read server =>
    unfold reply.Dns.route_server
    simp only [read, server, bind_ok, bind_tc_ok]
  | tcp read conn server =>
    unfold reply.Dns.route_server
    simp only [read, bind_ok, bind_tc_ok]
    rw [conn]
    simp only [bind_ok, bind_tc_ok, server]
  | closed read conn count =>
    unfold reply.Dns.route_server
    simp only [read, bind_ok, bind_tc_ok]
    rw [conn]
    simp only [bind_ok, bind_tc_ok, count]

private theorem run_of_route_server {s : Dns L S A C Q P X} {slot : Usize} {route : Route}
    {k : Usize} (h : reply.Dns.route_server s slot route = ok k) :
    RouteServerRun s slot route k := by
  unfold reply.Dns.route_server at h
  obtain ⟨p, read, h⟩ := bind_ok_inv h
  cases route with
  | Udp l remote => exact .udp read h
  | Tcp key =>
    obtain ⟨o, conn, h⟩ := bind_ok_inv h
    cases o with
    | none => exact .closed read conn h
    | some remote => exact .tcp read conn h

/-- The effect lemma of `Dns::route_server`. -/
theorem route_server_effect (s : Dns L S A C Q P X) (slot : Usize) (route : Route) (k : Usize) :
    reply.Dns.route_server s slot route = ok k ↔ RouteServerRun s slot route k :=
  ⟨run_of_route_server, route_server_of_run⟩

end DnsEffect.Reply
