import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Tick.UdpSource
import DnsEngine.Effect.Tick.UdpRoute
import DnsEngine.Lemmas.Resolver.UsablePort
import DnsEngine.Record.Clause.UdpRoute
import DnsEngine.Record.Notation

/-! # `tick::Dns::udp_route` against `rfc/dns`

`udp_route_rfc`: when `udp_route` picks a UDP route, its source port is in
`Dns.QueryPortRange` and not excluded, the source is of the server's family
(`Dns.Endpoint.SameFamily`), and the route is fresh for the ID (RFC 5452 9.2,
RFC 791 3.1, RFC 8200 3). The proof builds the statement through
`UdpRouteFacts`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

namespace DnsEngineRetry

variable {L S A C Q P X : Std.Usize}

local macro "portOf(" p:term ")" : term =>
  `(Fin.mk ($p).bv.toNat ($p).bv.isLt)

/-- RFC 5452 9.2, RFC 791 3.1, RFC 8200 3: when `tick::Dns::udp_route` selects
a UDP route, its source port lies in `Dns.QueryPortRange`, is not in the
configured exclusions, has `Dns.Endpoint.SameFamily` with the server, and is
fresh (`tick::Dns::fresh`) for `id`. -/
theorem udp_route_rfc
    (self : Dns L S A C Q P X) (slot : Std.Usize) (all_in : Bool)
    (id port : Std.U16) (srv : Std.Usize) (route : Route)
    (hslot : slot.val < L.val)
    (hx : self.config.excluded_count.val ≤ X.val)
    (hroute : tick.Dns.udp_route self slot all_in id port = ok (some (srv, route))) :
    Dns.QueryPortRange portOf(port) ∧
    portOf(port) ∉ (self.config.excluded.val.take self.config.excluded_count.val).map
      (fun p : Std.U16 => Fin.mk p.bv.toNat p.bv.isLt) ∧
    ∃ loc rem, route = .Udp loc rem ∧ loc.port = port ∧
      Dns.Endpoint.SameFamily epOf(loc) epOf(rem) ∧
      tick.Dns.fresh self route id = ok true := by
  -- the slot's range is not needed: `udp_route` reads the row itself (`UdpRouteRun.found`)
  have _ := hslot
  obtain ⟨bu, hbu, hbu_iff, -⟩ := DnsEngineConfig.usable_port_rfc self.config port hx
  match (DnsEffect.Tick.udp_route_effect _ _ _ _ _ _).mp hroute with
  | .found (use := use) (src := src) .. =>
    have hbt : bu = true := DnsEffect.Lib.ok_inj (hbu.symm.trans use)
    obtain ⟨hrange, hnex⟩ := hbu_iff.mp hbt
    obtain ⟨loc, rem, hs⟩ := ((DnsEffect.Tick.udp_source_effect _ _ _ _ _ _).mp src).some
    have hfam : Dns.Endpoint.SameFamily epOf(loc) epOf(rem) := by
      simp [Dns.Endpoint.SameFamily, hs.wide_eq, List.length_map, List.length_take,
        loc.addr.property, rem.addr.property]
    exact udp_route_facts_iff.mpr
      { range := hrange, not_excluded := hnex,
        source := ⟨loc, rem, udp_route_source_iff.mpr
          { route_eq := hs.route_eq, port_eq := hs.port_eq, family := hfam, fresh := hs.fresh }⟩ }

end DnsEngineRetry
