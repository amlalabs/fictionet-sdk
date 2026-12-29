import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Record.Notation

/-! # What `udp_route_rfc` states, by name

`UdpRouteFacts` names the parts of `DnsEngineRetry.udp_route_rfc`'s
conclusion and `UdpRouteSource` the route it picked; `udp_route_facts_iff`
and `udp_route_source_iff` say they are the statement's conjunctions. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses
open DnsEngineNotation

namespace DnsEngineRetry

variable {L S A C Q P X : Std.Usize}

local macro "portOf(" p:term ")" : term =>
  `(Fin.mk ($p).bv.toNat ($p).bv.isLt)

/-- The UDP route `udp_route_rfc` states, by name: from `loc` with the
chosen port toward `rem`, of one family, fresh for `id`. -/
structure UdpRouteSource (s0 : Dns L S A C Q P X) (id port : Std.U16) (route : Route)
    (loc rem : Endpoint) : Prop where
  /-- The route is UDP from `loc` to `rem`. -/
  route_eq : route = .Udp loc rem
  /-- `loc` has the chosen port. -/
  port_eq : loc.port = port
  /-- `loc` and `rem` are of one family. -/
  family : Dns.Endpoint.SameFamily epOf(loc) epOf(rem)
  /-- The route and `id` are fresh. -/
  fresh : tick.Dns.fresh s0 route id = ok true

/-- `UdpRouteSource` is the conjunction `udp_route_rfc` states of the route. -/
theorem udp_route_source_iff {s0 : Dns L S A C Q P X} {id port : Std.U16} {route : Route}
    {loc rem : Endpoint} :
    (route = .Udp loc rem ∧ loc.port = port ∧ Dns.Endpoint.SameFamily epOf(loc) epOf(rem) ∧
      tick.Dns.fresh s0 route id = ok true) ↔ UdpRouteSource s0 id port route loc rem := by
  constructor
  · rintro ⟨route_eq, port_eq, family, fresh⟩
    exact { route_eq, port_eq, family, fresh }
  · intro h
    exact ⟨h.route_eq, h.port_eq, h.family, h.fresh⟩

/-- What `udp_route_rfc` states, by name. -/
structure UdpRouteFacts (s0 : Dns L S A C Q P X) (id port : Std.U16) (route : Route) : Prop where
  /-- The port is in the query port range. -/
  range : Dns.QueryPortRange portOf(port)
  /-- The port is not excluded. -/
  not_excluded : portOf(port) ∉ (s0.config.excluded.val.take s0.config.excluded_count.val).map
    (fun p : Std.U16 => Fin.mk p.bv.toNat p.bv.isLt)
  /-- The route the port goes on. -/
  source : ∃ loc rem, route = .Udp loc rem ∧ loc.port = port ∧
    Dns.Endpoint.SameFamily epOf(loc) epOf(rem) ∧
    tick.Dns.fresh s0 route id = ok true

/-- `UdpRouteFacts` is the conjunction `udp_route_rfc` states. -/
theorem udp_route_facts_iff {s0 : Dns L S A C Q P X} {id port : Std.U16} {route : Route} :
    (Dns.QueryPortRange portOf(port) ∧
      portOf(port) ∉ (s0.config.excluded.val.take s0.config.excluded_count.val).map
        (fun p : Std.U16 => Fin.mk p.bv.toNat p.bv.isLt) ∧
      ∃ loc rem, route = .Udp loc rem ∧ loc.port = port ∧
        Dns.Endpoint.SameFamily epOf(loc) epOf(rem) ∧
        tick.Dns.fresh s0 route id = ok true) ↔ UdpRouteFacts s0 id port route := by
  constructor
  · rintro ⟨range, not_excluded, source⟩
    exact { range, not_excluded, source }
  · intro h
    exact ⟨h.range, h.not_excluded, h.source⟩

end DnsEngineRetry
