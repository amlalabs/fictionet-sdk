import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.L3Loop

/-! # `Dns::udp_route`, the one place proofs read it

`udp_route slot all_in id port` picks the server and route the next UDP
query of the lookup in slot `slot` goes to, with ID `id` from local port
`port`: none when the port is not usable or another lookup holds it;
otherwise the first of the lookup's servers that is next in turn
(`lookup::is_next`), whose wait has passed (`lookup::ready`) and that has a
source (`Dns::udp_source`); none when no server qualifies.
`udp_route_effect` states a run as `UdpRouteRun`; this file is the only
proof that unfolds `tick.Dns.udp_route` or its loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Tick

variable {L S A C Q P X : Usize}

/-- Server `j` of the lookup row `row` is passed over: it is not next in
turn or not due, or it has no source. -/
inductive UdpRouteSkip (s : Dns L S A C Q P X) (slot : Usize) (row : Pending S A)
    (all_in : Bool) (id port : U16) (j : Usize) : Prop
  | notDue {b b1 : Bool} (next : lookup.is_next row j s.config.retry_limit all_in = ok b)
      (ready : lookup.ready row j s.now = ok b1) (no : (b && b1) = false)
  | noSource (next : lookup.is_next row j s.config.retry_limit all_in = ok true)
      (ready : lookup.ready row j s.now = ok true)
      (src : tick.Dns.udp_source s slot j id port = ok none)

/-- Server `j` is taken, with the route its source gave. -/
private inductive UdpRouteHit (s : Dns L S A C Q P X) (slot : Usize) (row : Pending S A)
    (all_in : Bool) (id port : U16) : Usize → Option (Usize × Route) → Prop
  | mk {j : Usize} {route : Route}
      (next : lookup.is_next row j s.config.retry_limit all_in = ok true)
      (ready : lookup.ready row j s.now = ok true)
      (src : tick.Dns.udp_source s slot j id port = ok (some route)) :
      UdpRouteHit s slot row all_in id port j (some (j, route))

/-- What a run of `udp_route` answered. -/
inductive UdpRouteRun (s : Dns L S A C Q P X) (slot : Usize) (all_in : Bool) (id port : U16) :
    Option (Usize × Route) → Prop
  /-- The port is not usable. -/
  | unusable (use : Config.usable_port s.config port = ok false) :
      UdpRouteRun s slot all_in id port none
  /-- Another lookup holds the port. -/
  | taken {key : table.PortTaken} (use : Config.usable_port s.config port = ok true)
      (keyPort : key.port = port)
      (held : slots.Slots.any (Pending.Insts.CoreMarkerCopy S A)
        (table.PortTaken.Insts.Fictionet_engine_dnsTableTestPending S A) s.lookups key =
          ok true) :
      UdpRouteRun s slot all_in id port none
  /-- Server `i` is the first that qualifies. -/
  | found {key : table.PortTaken} {row : Pending S A} {n i : Usize} {route : Route}
      (use : Config.usable_port s.config port = ok true) (keyPort : key.port = port)
      (free : slots.Slots.any (Pending.Insts.CoreMarkerCopy S A)
        (table.PortTaken.Insts.Fictionet_engine_dnsTableTestPending S A) s.lookups key =
          ok false)
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (count : lookup.server_count row.request = ok n) (below : i.val < n.val)
      (next : lookup.is_next row i s.config.retry_limit all_in = ok true)
      (ready : lookup.ready row i s.now = ok true)
      (src : tick.Dns.udp_source s slot i id port = ok (some route))
      (before : ∀ j : Usize, j.val < i.val → UdpRouteSkip s slot row all_in id port j) :
      UdpRouteRun s slot all_in id port (some (i, route))
  /-- Every server is passed over. -/
  | none {key : table.PortTaken} {row : Pending S A} {n : Usize}
      (use : Config.usable_port s.config port = ok true) (keyPort : key.port = port)
      (free : slots.Slots.any (Pending.Insts.CoreMarkerCopy S A)
        (table.PortTaken.Insts.Fictionet_engine_dnsTableTestPending S A) s.lookups key =
          ok false)
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (count : lookup.server_count row.request = ok n)
      (all : ∀ j : Usize, j.val < n.val → UdpRouteSkip s slot row all_in id port j) :
      UdpRouteRun s slot all_in id port none

private theorem udp_route_loop_iff (s : Dns L S A C Q P X) (slot : Usize) (row : Pending S A)
    (read : Array.index_usize s.lookups.rows slot = ok row) (all_in : Bool) (id port : U16)
    (n start : Usize) (r : Option (Usize × Route)) :
    tick.Dns.udp_route_loop s.now s.connection_count s.opening_count s.client_credits s.draw
        s.server_idle s.output s.config.work_limit s.config.max_retained s.config.max_lookups
        s.config.udp_receive s.config.udp_minimum s.config.no_history s.config.retry_limit
        s.config.tcp_wait s.config.server_idle s.config.sources s.config.source_count
        s.config.excluded s.config.excluded_count s.config.unicast s.config.unicast_count
        s.lookups.rows s.lookups.order s.lookups.count s.rtts s.connections s.opening slot all_in
        id port s.config.retry_limit n start = ok r ↔
      LoopFirst n (UdpRouteSkip s slot row all_in id port) (UdpRouteHit s slot row all_in id port)
        none start r := by
  apply loopSearch_iff (fun i => tick.Dns.udp_route_loop s.now s.connection_count
    s.opening_count s.client_credits s.draw s.server_idle s.output s.config.work_limit
    s.config.max_retained s.config.max_lookups s.config.udp_receive s.config.udp_minimum
    s.config.no_history s.config.retry_limit s.config.tcp_wait s.config.server_idle
    s.config.sources s.config.source_count s.config.excluded s.config.excluded_count
    s.config.unicast s.config.unicast_count s.lookups.rows s.lookups.order s.lookups.count
    s.rtts s.connections s.opening slot all_in id port s.config.retry_limit n i)
  · intro i r hge
    have hn : ¬ i < n := by scalar_tac
    conv_lhs => unfold tick.Dns.udp_route_loop
    simp only [hn, ↓reduceIte]
    exact ⟨fun h => (ok_inj h).symm, fun h => by rw [h]⟩
  · intro i i1 r hlt inc
    have hl : i < n := by scalar_tac
    conv_lhs => unfold tick.Dns.udp_route_loop
    simp only [hl, ↓reduceIte, read, bind_ok]
    constructor
    · intro h
      obtain ⟨b, hb, h⟩ := bind_ok_inv h
      obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
      by_cases hbb : (b && b1) = true
      · obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.mp hbb
        simp only [Bool.and_self, ↓reduceIte] at h
        obtain ⟨o2, ho2, h⟩ := bind_ok_inv h
        cases o2 with
        | none =>
          simp only [inc, bind_ok] at h
          exact Or.inr ⟨.noSource hb hb1 ho2, h⟩
        | some route =>
          simp only at h
          rw [← ok_inj h]
          exact Or.inl (.mk hb hb1 ho2)
      · have hf : (b && b1) = false := by simpa using hbb
        simp only [hf, Bool.false_eq_true, ↓reduceIte, inc, bind_ok] at h
        exact Or.inr ⟨.notDue hb hb1 hf, h⟩
    · rintro (hit | ⟨sk, h⟩)
      · cases hit with
        | mk next ready src =>
          rw [next, bind_ok, ready, bind_ok]
          simp only [Bool.and_self, ↓reduceIte]
          rw [src, bind_ok]
      · cases sk with
        | notDue next ready no =>
          rw [next, bind_ok, ready, bind_ok]
          simp only [no, Bool.false_eq_true, ↓reduceIte, inc, bind_ok]
          exact h
        | noSource next ready src =>
          rw [next, bind_ok, ready, bind_ok]
          simp only [Bool.and_self, ↓reduceIte]
          rw [src, bind_ok]
          simp only [inc, bind_ok]
          exact h

private theorem run_of_udp_route {s : Dns L S A C Q P X} {slot : Usize} {all_in : Bool}
    {id port : U16} {r : Option (Usize × Route)}
    (h : tick.Dns.udp_route s slot all_in id port = ok r) : UdpRouteRun s slot all_in id port r := by
  unfold tick.Dns.udp_route at h
  obtain ⟨b, use, h⟩ := bind_ok_inv h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [← ok_inj h]; exact .unusable use
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨b1, held, h⟩ := bind_ok_inv h
    cases b1 with
    | true =>
      simp only [↓reduceIte] at h
      rw [← ok_inj h]; exact .taken (key := table.PortTaken.mk port) use rfl held
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨row, read, h⟩ := bind_ok_inv h
      obtain ⟨n, count, h⟩ := bind_ok_inv h
      rw [udp_route_loop_iff s slot row read] at h
      cases h with
      | hit _ below before hit =>
        cases hit with
        | mk next ready src =>
          exact .found (key := table.PortTaken.mk port) use rfl held read count below next ready
            src
            (fun j hj => before j (Nat.zero_le _) hj)
      | none all =>
        exact .none (key := table.PortTaken.mk port) use rfl held read count
          (fun j hj => all j (Nat.zero_le _) hj)

private theorem udp_route_of_run {s : Dns L S A C Q P X} {slot : Usize} {all_in : Bool}
    {id port : U16} {r : Option (Usize × Route)}
    (run : UdpRouteRun s slot all_in id port r) : tick.Dns.udp_route s slot all_in id port = ok r := by
  unfold tick.Dns.udp_route
  cases run with
  | unusable use => simp only [use, bind_ok, Bool.false_eq_true, ↓reduceIte]
  | @taken key use keyPort held =>
    cases key; subst keyPort
    simp only [use, bind_ok, ↓reduceIte, held]
  | @found key _ _ _ _ use keyPort free read count below next ready src before =>
    cases key; subst keyPort
    simp only [use, bind_ok, ↓reduceIte, free, Bool.false_eq_true, read, count]
    rw [udp_route_loop_iff s slot _ read]
    exact .hit (Nat.zero_le _) below (fun j _ hj => before j hj) (.mk next ready src)
  | @none key _ _ use keyPort free read count all =>
    cases key; subst keyPort
    simp only [use, bind_ok, ↓reduceIte, free, Bool.false_eq_true, read, count]
    rw [udp_route_loop_iff s slot _ read]
    exact .none (fun j _ hj => all j hj)

/-- The effect lemma of `Dns::udp_route`. -/
theorem udp_route_effect (s : Dns L S A C Q P X) (slot : Usize) (all_in : Bool) (id port : U16)
    (r : Option (Usize × Route)) :
    tick.Dns.udp_route s slot all_in id port = ok r ↔ UdpRouteRun s slot all_in id port r :=
  ⟨run_of_udp_route, udp_route_of_run⟩

/-! ## res-rest -/

/-- A run that finds server `i`, for a port no lookup holds under any key on
that port: the key is the one the body builds. -/
theorem udp_route_found {s : Dns L S A C Q P X} {slot : Usize} {all_in : Bool} {id port : U16}
    {row : Pending S A} {n i : Usize} {route : Route}
    (use : Config.usable_port s.config port = ok true)
    (free : ∀ key : table.PortTaken, key.port = port →
      slots.Slots.any (Pending.Insts.CoreMarkerCopy S A)
        (table.PortTaken.Insts.Fictionet_engine_dnsTableTestPending S A) s.lookups key = ok false)
    (read : Array.index_usize s.lookups.rows slot = ok row)
    (count : lookup.server_count row.request = ok n) (below : i.val < n.val)
    (next : lookup.is_next row i s.config.retry_limit all_in = ok true)
    (ready : lookup.ready row i s.now = ok true)
    (src : tick.Dns.udp_source s slot i id port = ok (some route))
    (before : ∀ j : Usize, j.val < i.val → UdpRouteSkip s slot row all_in id port j) :
    tick.Dns.udp_route s slot all_in id port = ok (some (i, route)) := by
  unfold tick.Dns.udp_route
  simp only [use, bind_ok, ↓reduceIte, free, Bool.false_eq_true, read, count]
  rw [udp_route_loop_iff s slot _ read]
  exact .hit (Nat.zero_le _) below (fun j _ hj => before j hj) (.mk next ready src)

end DnsEffect.Tick
