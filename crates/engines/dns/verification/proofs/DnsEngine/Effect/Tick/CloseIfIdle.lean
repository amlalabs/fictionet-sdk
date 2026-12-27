import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::close_if_idle`, the one place proofs read it

`close_if_idle` (`idleDue` and its close) closes connection `at` when its
idle time (`idle_ms`) has passed since its last activity, no lookup waits to
send on it (`awaited`), no work is in flight or queued on it
(`outstanding`), and the queue has a place for the
close (`room`): the connection leaves the table (`table::remove` with
`KeyIs`) and its close is queued. It says whether it closed. A position past
the table changes nothing. `close_if_idle_effect` states a run as
`CloseIfIdleRun`.

This file is the only one that unfolds `tick.Dns.close_if_idle`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Tick

variable {L S A C Q P X : Usize}

/-- What a run of `close_if_idle` on connection `at` did, and whether the
connection closed. -/
inductive CloseIfIdleRun (s : Dns L S A C Q P X) (at_ : Usize) :
    Bool → Dns L S A C Q P X → Prop
  | outside (out : at_ ≥ C) : CloseIfIdleRun s at_ false s
  | early {conn : Connection} {idle : U64}
      (inside : ¬ at_ ≥ C)
      (read : Array.index_usize s.connections at_ = ok conn)
      (idleMs : wake.Dns.idle_ms s conn.client = ok idle)
      (young : idle > s.now) :
      CloseIfIdleRun s at_ false s
  | active {conn : Connection} {idle since : U64}
      (inside : ¬ at_ ≥ C)
      (read : Array.index_usize s.connections at_ = ok conn)
      (idleMs : wake.Dns.idle_ms s conn.client = ok idle)
      (due : ¬ idle > s.now)
      (cutoff : s.now - idle = ok since)
      (recent : conn.activity > since) :
      CloseIfIdleRun s at_ false s
  | awaited {conn : Connection} {idle since : U64}
      (inside : ¬ at_ ≥ C)
      (read : Array.index_usize s.connections at_ = ok conn)
      (idleMs : wake.Dns.idle_ms s conn.client = ok idle)
      (due : ¬ idle > s.now)
      (cutoff : s.now - idle = ok since)
      (idleSince : ¬ conn.activity > since)
      (waits : wake.Dns.awaited s conn = ok true) :
      CloseIfIdleRun s at_ false s
  | busy {conn : Connection} {idle since : U64} {s1 : Dns L S A C Q P X}
      (inside : ¬ at_ ≥ C)
      (read : Array.index_usize s.connections at_ = ok conn)
      (idleMs : wake.Dns.idle_ms s conn.client = ok idle)
      (due : ¬ idle > s.now)
      (cutoff : s.now - idle = ok since)
      (idleSince : ¬ conn.activity > since)
      (alone : wake.Dns.awaited s conn = ok false)
      (outstanding : wake.Dns.outstanding s conn.key = ok (true, s1)) :
      CloseIfIdleRun s at_ false s1
  | full {conn : Connection} {idle since : U64} {s1 : Dns L S A C Q P X}
      (inside : ¬ at_ ≥ C)
      (read : Array.index_usize s.connections at_ = ok conn)
      (idleMs : wake.Dns.idle_ms s conn.client = ok idle)
      (due : ¬ idle > s.now)
      (cutoff : s.now - idle = ok since)
      (idleSince : ¬ conn.activity > since)
      (alone : wake.Dns.awaited s conn = ok false)
      (outstanding : wake.Dns.outstanding s conn.key = ok (false, s1))
      (room : Dns.room s1 = ok false) :
      CloseIfIdleRun s at_ false s1
  | closed {conn : Connection} {idle since : U64} {s1 s' : Dns L S A C Q P X} {count : Usize}
      {conns : Array Connection C}
      (inside : ¬ at_ ≥ C)
      (read : Array.index_usize s.connections at_ = ok conn)
      (idleMs : wake.Dns.idle_ms s conn.client = ok idle)
      (due : ¬ idle > s.now)
      (cutoff : s.now - idle = ok since)
      (idleSince : ¬ conn.activity > since)
      (alone : wake.Dns.awaited s conn = ok false)
      (outstanding : wake.Dns.outstanding s conn.key = ok (false, s1))
      (room : Dns.room s1 = ok true)
      (remove : table.remove Connection.Insts.CoreMarkerCopy
        table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection s1.connections
        s1.connection_count conn.key = ok (count, conns))
      (enqueue : Dns.enqueue { s1 with connection_count := count, connections := conns }
        (Queued.Close conn.key) = ok s') :
      CloseIfIdleRun s at_ true s'

private theorem close_if_idle_of_run {s s' : Dns L S A C Q P X} {at_ : Usize} {b : Bool}
    (run : CloseIfIdleRun s at_ b s') : tick.Dns.close_if_idle s at_ = ok (b, s') := by
  unfold tick.Dns.close_if_idle
  cases run with
  | outside out => simp only [out, ↓reduceIte]
  | early inside read idleMs young =>
    simp only [inside, ↓reduceIte, read, idleMs, young, bind_ok]
  | active inside read idleMs due cutoff recent =>
    simp only [inside, ↓reduceIte, read, idleMs, due, cutoff, recent, bind_ok]
  | awaited inside read idleMs due cutoff idleSince waits =>
    simp only [inside, ↓reduceIte, read, idleMs, due, cutoff, idleSince, waits, bind_ok]
  | busy inside read idleMs due cutoff idleSince alone outstanding =>
    simp only [inside, ↓reduceIte, read, idleMs, due, cutoff, idleSince, alone, outstanding,
      bind_ok, uncurry_apply_pair, Bool.false_eq_true]
  | full inside read idleMs due cutoff idleSince alone outstanding room =>
    simp only [inside, ↓reduceIte, read, idleMs, due, cutoff, idleSince, alone, outstanding,
      room, bind_ok, uncurry_apply_pair, Bool.false_eq_true]
  | closed inside read idleMs due cutoff idleSince alone outstanding room remove enqueue =>
    simp only [inside, ↓reduceIte, read, idleMs, due, cutoff, idleSince, alone, outstanding,
      room, remove, enqueue, bind_ok, uncurry_apply_pair,
      Bool.false_eq_true]

private theorem run_of_close_if_idle {s s' : Dns L S A C Q P X} {at_ : Usize} {b : Bool}
    (h : tick.Dns.close_if_idle s at_ = ok (b, s')) : CloseIfIdleRun s at_ b s' := by
  unfold tick.Dns.close_if_idle at h
  by_cases out : at_ ≥ C
  · simp only [out, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .outside out
  simp only [out, ↓reduceIte] at h
  obtain ⟨conn, read, h⟩ := bind_ok_inv h
  obtain ⟨idle, idleMs, h⟩ := bind_ok_inv h
  by_cases young : idle > s.now
  · simp only [young, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .early out read idleMs young
  simp only [young, ↓reduceIte] at h
  obtain ⟨since, cutoff, h⟩ := bind_ok_inv h
  by_cases recent : conn.activity > since
  · simp only [recent, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .active out read idleMs young cutoff recent
  simp only [recent, ↓reduceIte] at h
  obtain ⟨waited, awaited, h⟩ := bind_ok_inv h
  cases waited with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .awaited out read idleMs young cutoff recent awaited
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨kept, s1⟩, outstanding, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases kept with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .busy out read idleMs young cutoff recent awaited outstanding
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨free, room, h⟩ := bind_ok_inv h
    cases free with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨count, conns⟩, remove, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨s2, enqueue, h⟩ := bind_ok_inv h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact .closed out read idleMs young cutoff recent awaited outstanding room remove enqueue
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact .full out read idleMs young cutoff recent awaited outstanding room

/-- The effect lemma of `Dns::close_if_idle`. -/
theorem close_if_idle_effect (s s' : Dns L S A C Q P X) (at_ : Usize) (b : Bool) :
    tick.Dns.close_if_idle s at_ = ok (b, s') ↔ CloseIfIdleRun s at_ b s' :=
  ⟨run_of_close_if_idle, close_if_idle_of_run⟩

end DnsEffect.Tick
