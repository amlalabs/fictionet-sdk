import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::service_tcp`, the one place proofs read it

`service_tcp at slot all_in` serves the TCP lookup in slot `slot` (at
position `at` of the lookup order) on a tick. When one of its next servers
has an open client connection (`tcp_server`), it takes the drawn query ID
and sends on the connection `tcp_route` picks, with the configured
`tcp_wait`, or drops the draw when there is none. Otherwise `open_choice`
decides: wait for a connection being opened, open one (`start_open`), or
finish the lookup as `Exhausted` and answer `true`. `service_tcp_effect`
states a run as `ServiceTcpRun`; this file is the only proof that unfolds
`tick.Dns.service_tcp`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Tick

variable {L S A C Q P X : Usize}

/-- What a run of `service_tcp` did, and whether it finished the lookup. -/
inductive ServiceTcpRun (s : Dns L S A C Q P X) (at_ slot : Usize) (all_in : Bool) :
    Bool → Dns L S A C Q P X → Prop
  /-- A connection is open, but no query ID is drawn: nothing changes. -/
  | noDraw (server : tick.Dns.tcp_server s slot all_in = ok true) (draw : s.draw = none) :
      ServiceTcpRun s at_ slot all_in false s
  /-- No route for the drawn ID: the draw is dropped. -/
  | noRoute {id port : U16} (server : tick.Dns.tcp_server s slot all_in = ok true)
      (draw : s.draw = some (id, port)) (pick : tick.Dns.tcp_route s slot all_in id = ok none) :
      ServiceTcpRun s at_ slot all_in false { s with draw := none }
  /-- The query is sent on connection `key` to server `srv`. -/
  | sent {id port : U16} {srv : Usize} {key : U64} {s1 : Dns L S A C Q P X}
      (server : tick.Dns.tcp_server s slot all_in = ok true)
      (draw : s.draw = some (id, port))
      (pick : tick.Dns.tcp_route s slot all_in id = ok (some (srv, key)))
      (send : tick.Dns.send s slot srv (.Tcp key) id s.config.tcp_wait all_in = ok s1) :
      ServiceTcpRun s at_ slot all_in false s1
  /-- No open connection; one is being opened: nothing changes. -/
  | wait {row : Pending S A} (server : tick.Dns.tcp_server s slot all_in = ok false)
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (choice : tick.open_choice row s.config s.opening s.opening_count all_in = ok .Wait) :
      ServiceTcpRun s at_ slot all_in false s
  /-- No open connection: one is opened from `loc` to `remote`. -/
  | opens {row : Pending S A} {loc remote : Endpoint} {s1 : Dns L S A C Q P X}
      (server : tick.Dns.tcp_server s slot all_in = ok false)
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (choice : tick.open_choice row s.config s.opening s.opening_count all_in =
        ok (.Open loc remote))
      (start : tick.Dns.start_open s slot loc remote = ok s1) :
      ServiceTcpRun s at_ slot all_in false s1
  /-- No server left: the lookup finishes as `Exhausted`. -/
  | exhausted {row : Pending S A} {s1 : Dns L S A C Q P X}
      (server : tick.Dns.tcp_server s slot all_in = ok false)
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (choice : tick.open_choice row s.config s.opening s.opening_count all_in = ok .Nothing)
      (finish : tick.Dns.finish s at_ .Exhausted = ok s1) :
      ServiceTcpRun s at_ slot all_in true s1

private theorem run_of_service_tcp {s s' : Dns L S A C Q P X} {at_ slot : Usize} {all_in : Bool}
    {b : Bool} (h : tick.Dns.service_tcp s at_ slot all_in = ok (b, s')) :
    ServiceTcpRun s at_ slot all_in b s' := by
  unfold tick.Dns.service_tcp at h
  obtain ⟨b0, server, h⟩ := bind_ok_inv h
  cases b0 with
  | true =>
    simp only [↓reduceIte] at h
    cases hd : s.draw with
    | none =>
      rw [hd] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact .noDraw server hd
    | some p =>
      obtain ⟨id, port⟩ := p
      rw [hd] at h
      simp only at h
      obtain ⟨o, pick, h⟩ := bind_ok_inv h
      cases o with
      | none =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact .noRoute server hd pick
      | some p1 =>
        obtain ⟨srv, key⟩ := p1
        simp only at h
        obtain ⟨s1, send, h⟩ := bind_ok_inv h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact .sent server hd pick send
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨row, read, h⟩ := bind_ok_inv h
    obtain ⟨choice, hc, h⟩ := bind_ok_inv h
    cases choice with
    | Wait =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact .wait server read hc
    | Open loc remote =>
      simp only at h
      obtain ⟨s1, start, h⟩ := bind_ok_inv h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact .opens server read hc start
    | Nothing =>
      simp only at h
      obtain ⟨s1, fin, h⟩ := bind_ok_inv h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact .exhausted server read hc fin

/-- A bind whose first call answered `x`, read as the rest at `x`. -/
private theorem service_tcp_bind {α β : Type _} {m : Result α} {k : α → Result β} {x : α} {y : β}
    (hm : m = ok x) (hk : k x = ok y) : (m >>= k) = ok y := by
  rw [hm]; simp only [bind_tc_ok]; exact hk

private theorem service_tcp_of_run {s s' : Dns L S A C Q P X} {at_ slot : Usize} {all_in : Bool}
    {b : Bool} (run : ServiceTcpRun s at_ slot all_in b s') :
    tick.Dns.service_tcp s at_ slot all_in = ok (b, s') := by
  unfold tick.Dns.service_tcp
  cases run with
  | noDraw server draw => simp only [server, bind_ok, ↓reduceIte, draw]
  | noRoute server draw pick =>
    rw [server, bind_ok]
    simp only [↓reduceIte]
    rw [draw]
    exact service_tcp_bind pick rfl
  | sent server draw pick send =>
    rw [server, bind_ok]
    simp only [↓reduceIte]
    rw [draw]
    exact service_tcp_bind pick (service_tcp_bind send rfl)
  | wait server read choice =>
    simp only [server, bind_ok, Bool.false_eq_true, ↓reduceIte, read, choice]
  | opens server read choice start =>
    simp only [server, bind_ok, Bool.false_eq_true, ↓reduceIte, read, choice, start]
  | exhausted server read choice finish =>
    simp only [server, bind_ok, Bool.false_eq_true, ↓reduceIte, read, choice, finish]

/-- The effect lemma of `Dns::service_tcp`. -/
theorem service_tcp_effect (s s' : Dns L S A C Q P X) (at_ slot : Usize) (all_in : Bool)
    (b : Bool) :
    tick.Dns.service_tcp s at_ slot all_in = ok (b, s') ↔ ServiceTcpRun s at_ slot all_in b s' :=
  ⟨run_of_service_tcp, service_tcp_of_run⟩

end DnsEffect.Tick
