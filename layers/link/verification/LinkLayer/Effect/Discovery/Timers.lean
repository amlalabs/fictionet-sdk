import LinkLayer.Effect.MarkFree.Base

/-! # `discovery.Link.timers`: its three loops, then the next deadline

The body of `timers` is opened here only. `timers_eq` is the call, `timers_of_steps` runs it from
the runs of its steps, and `timers_steps` gives the steps of a run. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

open LinkMarkFree (Row Row49 rowOf)

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The link whose fields are `row`. -/
def linkOfRow (row : Row M A N O N6 R6 D6 Ow OU) : Link M A N O N6 R6 D6 Ow OU :=
  let (medium, receive_limit, device_mtu, address, addresses, addresses_len, ipv4_broadcasts,
    broadcasts_capacity, broadcasts_len, neighbours, neighbours_used, neighbour_hint, keep_ms,
    unreachable_ms, resolution_serial, nd, owed, owed_start, owed_len, owed_up, owed_up_start,
    owed_up_len, upward_notices, now, due, arp_due, deferred, last_deferral, prior_deferral) := row
  { medium, receive_limit, device_mtu, address, addresses, addresses_len, ipv4_broadcasts,
    broadcasts_capacity, broadcasts_len, neighbours, neighbours_used, neighbour_hint, keep_ms,
    unreachable_ms, resolution_serial, nd, owed, owed_start, owed_len, owed_up, owed_up_start,
    owed_up_len, upward_notices, now, due, arp_due, deferred, last_deferral, prior_deferral }

/-- The link whose fields are `row`, those of its Neighbor Discovery state among them. -/
def linkOfRow49 (row : Row49 M A N O N6 R6 D6 Ow OU) : Link M A N O N6 R6 D6 Ow OU :=
  let (medium, receive_limit, device_mtu, address, addresses, addresses_len, ipv4_broadcasts,
    broadcasts_capacity, broadcasts_len, neighbours, neighbours_used, neighbour_hint, keep_ms,
    unreachable_ms, resolution_serial, own, own_len, cache, routers, base_reachable_ms,
    reachable_ms, retrans_ms, cur_hop_limit, link_mtu, dad_transmits, solicitations, solicit_at,
    random, nonces, generation, router_told, router_next, dests, enabled, enabled_at, rs_delay,
    last_rs, ns_unheld, dest_next, owed, owed_start, owed_len, owed_up, owed_up_start,
    owed_up_len, upward_notices, now, due, arp_due, deferred, last_deferral, prior_deferral) := row
  { medium, receive_limit, device_mtu, address, addresses, addresses_len, ipv4_broadcasts,
    broadcasts_capacity, broadcasts_len, neighbours, neighbours_used, neighbour_hint, keep_ms,
    unreachable_ms, resolution_serial,
    nd := { own, own_len, cache, routers, base_reachable_ms, reachable_ms, retrans_ms,
            cur_hop_limit, link_mtu, dad_transmits, solicitations, solicit_at, random, nonces,
            generation, router_told, router_next, dests, enabled, enabled_at, rs_delay, last_rs,
            ns_unheld, dest_next },
    owed, owed_start, owed_len, owed_up, owed_up_start, owed_up_len, upward_notices, now, due,
    arp_due, deferred, last_deferral, prior_deferral }

/-- The fields of `s`, those of its Neighbor Discovery state among them. -/
def row49Of (s : Link M A N O N6 R6 D6 Ow OU) : Row49 M A N O N6 R6 D6 Ow OU :=
  (s.medium, s.receive_limit, s.device_mtu, s.address, s.addresses, s.addresses_len,
    s.ipv4_broadcasts, s.broadcasts_capacity, s.broadcasts_len, s.neighbours, s.neighbours_used,
    s.neighbour_hint, s.keep_ms, s.unreachable_ms, s.resolution_serial, s.nd.own, s.nd.own_len,
    s.nd.cache, s.nd.routers, s.nd.base_reachable_ms, s.nd.reachable_ms, s.nd.retrans_ms,
    s.nd.cur_hop_limit, s.nd.link_mtu, s.nd.dad_transmits, s.nd.solicitations, s.nd.solicit_at,
    s.nd.random, s.nd.nonces, s.nd.generation, s.nd.router_told, s.nd.router_next, s.nd.dests,
    s.nd.enabled, s.nd.enabled_at, s.nd.rs_delay, s.nd.last_rs, s.nd.ns_unheld, s.nd.dest_next,
    s.owed, s.owed_start, s.owed_len, s.owed_up, s.owed_up_start, s.owed_up_len, s.upward_notices,
    s.now, s.due, s.arp_due, s.deferred, s.last_deferral, s.prior_deferral)

/-- `timers` runs its loops over the own addresses, the Neighbor Cache and the routers, each on
the link the one before hands on, and then sets `due`. -/
theorem timers_eq (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) :
    discovery.Link.timers mem s now = (do
      let own ← discovery.Link.timers_loop0 mem s now 0#usize
      let cache ← discovery.Link.timers_loop1 mem (linkOfRow49 own) now 0#usize
      let routers ← discovery.Link.timers_loop2 mem (linkOfRow cache) now 0#usize
      let due ← discovery.Link.next_due mem (linkOfRow routers)
      ok { linkOfRow routers with due }) := rfl

variable {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64}

theorem timers_of_steps {own cache routers : Link M A N O N6 R6 D6 Ow OU} {due : U64}
    (loop0 : discovery.Link.timers_loop0 mem s now 0#usize = ok (row49Of own))
    (loop1 : discovery.Link.timers_loop1 mem own now 0#usize = ok (rowOf cache))
    (loop2 : discovery.Link.timers_loop2 mem cache now 0#usize = ok (rowOf routers))
    (next : discovery.Link.next_due mem routers = ok due) :
    discovery.Link.timers mem s now = ok { routers with due } := by
  have own_eq : linkOfRow49 (row49Of own) = own := rfl
  have cache_eq : linkOfRow (rowOf cache) = cache := rfl
  have routers_eq : linkOfRow (rowOf routers) = routers := rfl
  rw [timers_eq, loop0, Std.bind_ok, own_eq, loop1, Std.bind_ok, cache_eq, loop2, Std.bind_ok,
    routers_eq, next, Std.bind_ok]

theorem timers_steps (run : discovery.Link.timers mem s now = ok s') :
    ∃ own cache routers due,
      discovery.Link.timers_loop0 mem s now 0#usize = ok own ∧
      discovery.Link.timers_loop1 mem (linkOfRow49 own) now 0#usize = ok cache ∧
      discovery.Link.timers_loop2 mem (linkOfRow cache) now 0#usize = ok routers ∧
      discovery.Link.next_due mem (linkOfRow routers) = ok due ∧
      s' = { linkOfRow routers with due } := by
  rw [timers_eq] at run
  obtain ⟨own, loop0, run⟩ := Library.bind_ok_inv run
  obtain ⟨cache, loop1, run⟩ := Library.bind_ok_inv run
  obtain ⟨routers, loop2, run⟩ := Library.bind_ok_inv run
  obtain ⟨due, next, run⟩ := Library.bind_ok_inv run
  exact ⟨own, cache, routers, due, loop0, loop1, loop2, next, (Library.ok_inj run).symm⟩

end LinkEffect
