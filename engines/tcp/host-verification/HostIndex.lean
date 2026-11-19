module

public import FictionetEngineTcp
public import Endpoints
public import Table

@[expose] public section

/-! # The connection index as a finite map

The TCP host (`engines/tcp/src/host`) finds a connection's row from its
socket pair through `host.index.Hashed`. Its proofs use only `Refines`: the
index holds a finite map from pairs to rows (`Map`, a list whose pairs are
distinct), `find` reads it, `insert` of a pair it does not hold adds the
pair while fewer than `cap` are held, and `remove` takes the pair out. The
row a pair maps to is whatever the host inserted; the index never chooses
one.

`socket_pair_same_spec`: the translated `SocketPair.same` is equality.
-/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_engine_tcp

namespace TcpHostProofs

open TableProofs (ok_of_spec)

instance : DecidableEq host.Socket := fun a b =>
  decidable_of_iff (a.address = b.address ∧ a.port = b.port) (by
    cases a; cases b; simp)

instance : DecidableEq host.SocketPair := fun a b =>
  decidable_of_iff (a.local = b.local ∧ a.remote = b.remote) (by
    cases a; cases b; simp)

/-- RFC 9293 section 3.9.1.1: two pairs are the same connection exactly when
all four fields agree. -/
theorem socket_pair_same_spec (a b : host.SocketPair) :
    host.SocketPair.same a b = ok (decide (a = b)) := by
  obtain ⟨⟨la, lp⟩, ⟨ra, rp⟩⟩ := a
  obtain ⟨⟨la', lp'⟩, ⟨ra', rp'⟩⟩ := b
  simp only [host.SocketPair.same, EndpointsProofs.same_spec, bind_ok, ok.injEq]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, host.SocketPair.mk.injEq,
    host.Socket.mk.injEq]
  tauto

/-- A finite map from pairs to rows: each pair at most once. -/
abbrev Map := List (host.SocketPair × Usize)

/-- The pairs a map holds. -/
def Map.pairs (m : Map) : List host.SocketPair := m.map (·.1)

/-- The row `m` maps `p` to. -/
def Map.row (m : Map) (p : host.SocketPair) : Option Usize := m.lookup p

/-- An index's four operations hold the map its relation `R` names, for up
to `cap` pairs. -/
structure Refines {S : Type} (empty : Usize → U64 → U64 → Result (Option S))
    (find : S → host.SocketPair → Result (Option Usize))
    (insert : S → host.SocketPair → Usize → Result (Bool × S))
    (remove : S → host.SocketPair → Result S) (cap : Nat) (R : S → Map → Prop) : Prop where
  /-- An index made for at most `cap` rows is empty. -/
  empty : ∀ (rows : Usize) (k0 k1 : U64), rows.val ≤ cap →
    ∃ s, empty rows k0 k1 = ok (some s) ∧ R s []
  /-- Each pair is held at most once. -/
  nodup : ∀ s m, R s m → m.pairs.Nodup
  /-- `find` is the map's row. -/
  find : ∀ s m p, R s m → find s p = ok (m.row p)
  /-- A pair not held is added while fewer than `cap` are held. -/
  insert : ∀ s m p r, R s m → p ∉ m.pairs → m.length < cap →
    ∃ s', insert s p r = ok (true, s') ∧ R s' ((p, r) :: m)
  /-- `remove` takes the pair out and keeps every other pair's row. -/
  remove : ∀ s m p, R s m → ∃ s' m', remove s p = ok s' ∧ R s' m' ∧
    m'.pairs.Nodup ∧ (∀ q, m'.row q = if q = p then none else m.row q) ∧
    m'.length = (m.filter (fun e => e.1 ≠ p)).length

end TcpHostProofs
