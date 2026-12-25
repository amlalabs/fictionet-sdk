import IpLayer.Effect.Identification4
import IpLayer.Lemmas.Id4.CountedSent
import Ip.Facts.Machines

/-! # A datagram `wrap` sends, on the history of the counters

A `wrap` sends an atomic datagram and leaves the counters, or draws one
Identification for a datagram with DF clear. Either way the history of the
datagrams sent and the counters go on (`wrapped4_history`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open FictionetSpec.Ip
set_option autoImplicit false

namespace IpLayerId4

/-- The counter `Ipv4IdCountedHistory` reads for `d` is the one its tuple draws from. -/
theorem counterOf_eq {table : id4.Identifications} {tuple : id4.Tuple} {d : Ipv4Datagram}
    (key : Ipv4IdKey d = (tuple.source.val, tuple.destination.val, tuple.protocol.val)) :
    ipv4IdCounterOf (EndpointsProofs.ipv4IdCounter table.key 64) d = bucketOf table tuple := by
  simp only [Ipv4IdKey, Prod.mk.injEq] at key
  obtain ⟨src, dst, protocol⟩ := key
  have source : d.header.src = tuple.source.bv := BitVec.eq_of_toNat_eq src
  have destination : d.header.dst = tuple.destination.bv := BitVec.eq_of_toNat_eq dst
  simp only [ipv4IdCounterOf, bucketOf, source, destination, protocol]

/-- The history after a `wrap` at `clock` sent `d`, whose Identification is
the one drawn (`Issue`) or which is atomic and drew none. -/
theorem wrapped4_history
    {before after : id4.Identifications} {clock : U64} {t previous mdl : Nat}
    {history : List (Nat × Nat × Ipv4Datagram)} {d : Ipv4Datagram} {id : U16}
    {tuple : id4.Tuple} {df : Bool}
    (saved : Ipv4IdCountedHistory U64.max (EndpointsProofs.ipv4IdCounter before.key 64) previous
      (counters before) history)
    (time : t = clock.val) (later : previous ≤ t) (early : clock.val < U64.max) (alive : 0 < mdl)
    (dont : d.header.df = df) (atomic : df = true → Ipv4Atomic d)
    (key : Ipv4IdKey d = (tuple.source.val, tuple.destination.val, tuple.protocol.val))
    (read : d.header.identification.toNat = id.val)
    (selected : (df = true ∧ after = before) ∨
      (df = false ∧ ∃ lifetime : U64, lifetime.val = mdl ∧ Issue before after tuple clock lifetime id)) :
    after.key = before.key ∧
      Ipv4IdCountedHistory U64.max (EndpointsProofs.ipv4IdCounter after.key 64) clock.val
        (counters after) (history ++ [(t, mdl, d)]) := by
  subst t
  have current := saved.advance later
  rcases selected with ⟨set, rfl⟩ | ⟨clear, lifetime, rfl, issue⟩
  · exact ⟨rfl, current.append_atomic alive (atomic set)⟩
  · refine ⟨issue.key, ?_⟩
    rw [issue.key]
    have counter := counterOf_eq (table := before) key
    have nonAtomic : ¬ Ipv4Atomic d := fun h => by
      have := h.1
      rw [dont, clear] at this
      cases this
    have bound : id.val < 65536 := by scalar_tac
    refine current.issue early alive nonAtomic (fun fresh => ?_) ?_ ?_ ?_ (fun b other => ?_)
    · rw [counter] at fresh ⊢
      rw [read, ← issue.given fresh, Nat.mod_eq_of_lt bound]
    · rw [counter, issue.written, read, Nat.mod_mod]
    · rw [counter, issue.held]
      exact Nat.le_max_right _ _
    · rw [counter, issue.held]
      exact Nat.le_max_left _ _
    · rw [counter] at other
      exact issue.other b other

end IpLayerId4
