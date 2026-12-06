import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Record.Resolver.WithRow
import DnsEngine.Effect.Lib.Scalar

/-! # `Dns::service_udp`, the one place proofs read it

`service_udp at slot all_in` serves the UDP lookup in slot `slot` (at
position `at` of the lookup order) on a tick: with no server it can still
send to (`udp_wait` answers `none`) it finishes the lookup as `Exhausted`
and answers `true`; when the earliest server is not due yet it records that
time as the row's `next`; otherwise it takes the drawn query ID and port, and
sends on the route `udp_route` picks with the wait `route_delay` gives, or
drops the draw when there is no route. `service_udp_effect` states a run as
`ServiceUdpRun`; this file is the only proof that unfolds
`tick.Dns.service_udp`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Tick

variable {L S A C Q P X : Usize}

/-- What a run of `service_udp` did, and whether it finished the lookup. -/
inductive ServiceUdpRun (s : Dns L S A C Q P X) (at_ slot : Usize) (all_in : Bool) :
    Bool → Dns L S A C Q P X → Prop
  /-- No server left: the lookup finishes as `Exhausted`. -/
  | exhausted {row : Pending S A} {s1 : Dns L S A C Q P X}
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (wait : tick.udp_wait row s.config all_in = ok none)
      (finish : tick.Dns.finish s at_ .Exhausted = ok s1) :
      ServiceUdpRun s at_ slot all_in true s1
  /-- The earliest server is due later, at `time`: the row waits until then. -/
  | later {row : Pending S A} {time : U64}
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (wait : tick.udp_wait row s.config all_in = ok (some time)) (not_yet : s.now < time) :
      ServiceUdpRun s at_ slot all_in false (withRow s slot { row with next := time })
  /-- Due, but no query ID and port are drawn: nothing changes. -/
  | noDraw {row : Pending S A} {time : U64}
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (wait : tick.udp_wait row s.config all_in = ok (some time)) (due : ¬ s.now < time)
      (draw : s.draw = none) :
      ServiceUdpRun s at_ slot all_in false s
  /-- Due, but no route for the drawn ID and port: the draw is dropped. -/
  | noRoute {row : Pending S A} {time : U64} {id port : U16}
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (wait : tick.udp_wait row s.config all_in = ok (some time)) (due : ¬ s.now < time)
      (draw : s.draw = some (id, port))
      (pick : tick.Dns.udp_route s slot all_in id port = ok none) :
      ServiceUdpRun s at_ slot all_in false { s with draw := none }
  /-- Due, with a route: the query is sent. -/
  | sent {row : Pending S A} {time : U64} {id port : U16} {server : Usize} {route : Route}
      {d : U64} {s1 : Dns L S A C Q P X}
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (wait : tick.udp_wait row s.config all_in = ok (some time)) (due : ¬ s.now < time)
      (draw : s.draw = some (id, port))
      (pick : tick.Dns.udp_route s slot all_in id port = ok (some (server, route)))
      (delay : tick.Dns.route_delay s route = ok d)
      (send : tick.Dns.send s slot server route id d all_in = ok s1) :
      ServiceUdpRun s at_ slot all_in false s1

private theorem run_of_service_udp {s s' : Dns L S A C Q P X} {at_ slot : Usize} {all_in : Bool}
    {b : Bool} (h : tick.Dns.service_udp s at_ slot all_in = ok (b, s')) :
    ServiceUdpRun s at_ slot all_in b s' := by
  unfold tick.Dns.service_udp at h
  obtain ⟨row, read, h⟩ := bind_ok_inv h
  obtain ⟨o, wait, h⟩ := bind_ok_inv h
  cases o with
  | none =>
    obtain ⟨s1, fin, h⟩ := bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .exhausted read wait fin
  | some time =>
    simp only at h
    by_cases hl : s.now < time
    · simp only [gt_iff_lt, hl, ↓reduceIte] at h
      obtain ⟨⟨p1, back⟩, hmut, h⟩ := bind_ok_inv h
      rw [array_index_mut_ok _ slot row read] at hmut
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmut)
      simp only [uncurry_apply_pair] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact .later read wait hl
    · simp only [gt_iff_lt, hl, ↓reduceIte] at h
      cases hd : s.draw with
      | none =>
        rw [hd] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact .noDraw read wait hl hd
      | some p =>
        obtain ⟨id, port⟩ := p
        rw [hd] at h
        simp only at h
        obtain ⟨o1, pick, h⟩ := bind_ok_inv h
        cases o1 with
        | none =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
          exact .noRoute read wait hl hd pick
        | some p2 =>
          obtain ⟨server, route⟩ := p2
          simp only at h
          obtain ⟨d, delay, h⟩ := bind_ok_inv h
          obtain ⟨s1, send, h⟩ := bind_ok_inv h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
          exact .sent read wait hl hd pick delay send

/-- A bind whose first call answered `x`, read as the rest at `x`. -/
private theorem service_udp_bind {α β : Type _} {m : Result α} {k : α → Result β} {x : α} {y : β}
    (hm : m = ok x) (hk : k x = ok y) : (m >>= k) = ok y := by
  rw [hm]; simp only [bind_tc_ok]; exact hk

private theorem service_udp_of_run {s s' : Dns L S A C Q P X} {at_ slot : Usize} {all_in : Bool}
    {b : Bool} (run : ServiceUdpRun s at_ slot all_in b s') :
    tick.Dns.service_udp s at_ slot all_in = ok (b, s') := by
  unfold tick.Dns.service_udp
  cases run with
  | exhausted read wait finish => simp only [read, wait, finish, bind_ok]
  | later read wait not_yet =>
    simp only [read, wait, bind_ok, gt_iff_lt, not_yet, ↓reduceIte]
    rw [array_index_mut_ok _ slot _ read]
    simp only [bind_ok, uncurry_apply_pair]
    rfl
  | noDraw read wait due draw =>
    simp only [read, wait, bind_ok, gt_iff_lt, due, ↓reduceIte, draw]
  | noRoute read wait due draw pick =>
    simp only [read, wait, bind_ok, gt_iff_lt, due, ↓reduceIte]
    rw [draw]
    exact service_udp_bind pick rfl
  | sent read wait due draw pick delay send =>
    simp only [read, wait, bind_ok, gt_iff_lt, due, ↓reduceIte]
    rw [draw]
    exact service_udp_bind pick (service_udp_bind delay (service_udp_bind send rfl))

/-- The effect lemma of `Dns::service_udp`. -/
theorem service_udp_effect (s s' : Dns L S A C Q P X) (at_ slot : Usize) (all_in : Bool)
    (b : Bool) :
    tick.Dns.service_udp s at_ slot all_in = ok (b, s') ↔ ServiceUdpRun s at_ slot all_in b s' :=
  ⟨run_of_service_udp, service_udp_of_run⟩

/-- Waiting for a later server changes the `lookups` part only. -/
theorem service_udp_later_same (s : Dns L S A C Q P X) (slot : Usize) (row : Pending S A)
    (time : U64) :
    ∀ p, p ∉ [Part.lookups] → p.Same s (withRow s slot { row with next := time }) :=
  withRow_same s slot _

end DnsEffect.Tick
