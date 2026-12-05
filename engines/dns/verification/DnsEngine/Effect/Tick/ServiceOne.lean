import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::service_one`, the one place proofs read it

`service_one` (`ServiceOne`) services the lookup at list position `at` once.
A position past the table, a lookup not yet due, or a queue with no place
(`room`) changes nothing. A due lookup with no next server finishes with
`NoServers`; otherwise a TCP lookup goes to `service_tcp` and a UDP one to
`service_udp`. It says whether the lookup left the list.
`service_one_effect` states a run as `ServiceOneRun`; it is the only proof
that unfolds `tick.Dns.service_one`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Tick

variable {L S A C Q P X : Usize}

/-- A lookup row due now, with room in the queue, and the round and first
next server its service reads: `all_in_round`, `first_next` and the server
count of its request. -/
structure ServiceOneDue (s : Dns L S A C Q P X) (row : Pending S A) (allIn : Bool)
    (first count : Usize) : Prop where
  due : ¬ s.now < row.next
  room : Dns.room s = ok true
  round : lookup.all_in_round row s.config.retry_limit = ok allIn
  firstNext : lookup.first_next row s.config.retry_limit allIn = ok first
  servers : lookup.server_count row.request = ok count

/-- What a run of `service_one` at position `at` did, and whether the lookup
left the list. -/
inductive ServiceOneRun (s : Dns L S A C Q P X) (at_ : Usize) : Bool → Dns L S A C Q P X → Prop
  | outside {slot : Usize}
      (find : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot)
      (out : slot ≥ L) :
      ServiceOneRun s at_ false s
  | waiting {slot : Usize} {row : Pending S A}
      (find : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot)
      (inside : ¬ slot ≥ L)
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (early : s.now < row.next) :
      ServiceOneRun s at_ false s
  | full {slot : Usize} {row : Pending S A}
      (find : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot)
      (inside : ¬ slot ≥ L)
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (due : ¬ s.now < row.next)
      (room : Dns.room s = ok false) :
      ServiceOneRun s at_ false s
  | noServers {slot first count : Usize} {row : Pending S A} {allIn : Bool}
      {s' : Dns L S A C Q P X}
      (find : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot)
      (inside : ¬ slot ≥ L)
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (ready : ServiceOneDue s row allIn first count)
      (none : first ≥ count)
      (finish : tick.Dns.finish s at_ Failure.NoServers = ok s') :
      ServiceOneRun s at_ true s'
  | tcp {slot first count : Usize} {row : Pending S A} {allIn b : Bool}
      {s' : Dns L S A C Q P X}
      (find : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot)
      (inside : ¬ slot ≥ L)
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (ready : ServiceOneDue s row allIn first count)
      (some : ¬ first ≥ count)
      (overTcp : row.tcp = true)
      (serve : tick.Dns.service_tcp s at_ slot allIn = ok (b, s')) :
      ServiceOneRun s at_ b s'
  | udp {slot first count : Usize} {row : Pending S A} {allIn b : Bool}
      {s' : Dns L S A C Q P X}
      (find : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot)
      (inside : ¬ slot ≥ L)
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (ready : ServiceOneDue s row allIn first count)
      (some : ¬ first ≥ count)
      (overUdp : row.tcp = false)
      (serve : tick.Dns.service_udp s at_ slot allIn = ok (b, s')) :
      ServiceOneRun s at_ b s'

private theorem service_one_of_run {s s' : Dns L S A C Q P X} {at_ : Usize} {b : Bool}
    (run : ServiceOneRun s at_ b s') : tick.Dns.service_one s at_ = ok (b, s') := by
  unfold tick.Dns.service_one
  cases run with
  | outside find out => simp only [find, bind_ok, bind_tc_ok, out, ↓reduceIte]
  | waiting find inside read early =>
    simp only [find, bind_ok, bind_tc_ok, inside, ↓reduceIte, read, early]
  | full find inside read due room =>
    simp only [find, bind_ok, bind_tc_ok, inside, ↓reduceIte, read, due, room, Bool.false_eq_true]
  | noServers find inside read ready none finish =>
    simp only [find, bind_ok, bind_tc_ok, inside, ↓reduceIte, read, ready.due, ready.room,
      eq_self_iff_true, ready.round, ready.firstNext, ready.servers, none, finish]
  | tcp find inside read ready some overTcp serve =>
    simp only [find, bind_ok, bind_tc_ok, inside, ↓reduceIte, read, ready.due, ready.room,
      eq_self_iff_true, ready.round, ready.firstNext, ready.servers, some, overTcp, serve]
  | udp find inside read ready some overUdp serve =>
    simp only [find, bind_ok, bind_tc_ok, inside, ↓reduceIte, read, ready.due, ready.room,
      eq_self_iff_true, ready.round, ready.firstNext, ready.servers, some, overUdp,
      Bool.false_eq_true, serve]

private theorem run_of_service_one {s s' : Dns L S A C Q P X} {at_ : Usize} {b : Bool}
    (h : tick.Dns.service_one s at_ = ok (b, s')) : ServiceOneRun s at_ b s' := by
  unfold tick.Dns.service_one at h
  obtain ⟨slot, find, h⟩ := bind_ok_inv h
  by_cases out : slot ≥ L
  · simp only [out, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .outside find out
  simp only [out, ↓reduceIte] at h
  obtain ⟨row, read, h⟩ := bind_ok_inv h
  by_cases early : s.now < row.next
  · simp only [early, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .waiting find out read early
  simp only [early, ↓reduceIte] at h
  obtain ⟨free, room, h⟩ := bind_ok_inv h
  cases free with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .full find out read early room
  | true =>
    simp only [eq_self_iff_true, ↓reduceIte] at h
    obtain ⟨allIn, round, h⟩ := bind_ok_inv h
    obtain ⟨first, firstNext, h⟩ := bind_ok_inv h
    obtain ⟨count, servers, h⟩ := bind_ok_inv h
    have ready : ServiceOneDue s row allIn first count :=
      { due := early, room, round, firstNext, servers }
    by_cases none : first ≥ count
    · simp only [none, ↓reduceIte] at h
      obtain ⟨s1, finish, h⟩ := bind_ok_inv h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact .noServers find out read ready none finish
    · simp only [none, ↓reduceIte] at h
      cases overTcp : row.tcp with
      | true =>
        simp only [overTcp, eq_self_iff_true, ↓reduceIte] at h
        exact .tcp find out read ready none overTcp h
      | false =>
        simp only [overTcp, Bool.false_eq_true, ↓reduceIte] at h
        exact .udp find out read ready none overTcp h

/-- The effect lemma of `Dns::service_one`. -/
theorem service_one_effect (s s' : Dns L S A C Q P X) (at_ : Usize) (b : Bool) :
    tick.Dns.service_one s at_ = ok (b, s') ↔ ServiceOneRun s at_ b s' :=
  ⟨run_of_service_one, service_one_of_run⟩

end DnsEffect.Tick
