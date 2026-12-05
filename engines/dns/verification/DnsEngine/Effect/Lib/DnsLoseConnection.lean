import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.DnsReleaseUnsent

/-! # `Dns::lose_connection`, the one place proofs read it

`lose_connection` handles a connection with key `key` that closed: its
unsent TCP queries are given back to their lookups (`release_unsent`), the
connection leaves the table (`table::remove` by key), the queued outputs
that use it leave the output queue (`table::drop_where` by `Uses`), and the
lookups lose it (`lookup::lose_all`). `dns_lose_connection_effect` states a
run as `DnsLoseConnectionRun`; it is the only proof that unfolds
`Dns.lose_connection`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

variable {L S A C Q P X : Usize}

/-- What a run of `lose_connection` on key `key` did. -/
inductive DnsLoseConnectionRun (s : Dns L S A C Q P X) (key : U64) : Dns L S A C Q P X → Prop
  | run {s1 : Dns L S A C Q P X} {i : Usize} {a : Array Connection C}
      {q : fictionet_core.queue.Queue Queued Q} {sl : slots.Slots (Pending S A) L}
      (release : Dns.release_unsent s key = ok s1)
      (remove : table.remove Connection.Insts.CoreMarkerCopy
        table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection
        s1.connections s1.connection_count key = ok (i, a))
      (drop : table.drop_where table.Uses.Insts.Fictionet_engine_dnsTableTestQueued
        s1.output key = ok q)
      (lose : lookup.lose_all s1.lookups key s1.now = ok sl) :
      DnsLoseConnectionRun s key
        { s1 with connection_count := i, output := q, lookups := sl, connections := a }

private theorem dns_lose_connection_of_run {s s' : Dns L S A C Q P X} {key : U64}
    (run : DnsLoseConnectionRun s key s') : Dns.lose_connection s key = ok s' := by
  cases run with
  | run release remove drop lose =>
    unfold Dns.lose_connection
    simp only [release, bind_ok, bind_tc_ok]
    rw [remove]
    simp only [bind_ok, bind_tc_ok, uncurry_apply_pair, drop, lose]

private theorem dns_lose_connection_run_of {s s' : Dns L S A C Q P X} {key : U64}
    (h : Dns.lose_connection s key = ok s') : DnsLoseConnectionRun s key s' := by
  unfold Dns.lose_connection at h
  obtain ⟨s1, release, h⟩ := bind_ok_inv h
  obtain ⟨⟨i, a⟩, remove, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨q, drop, h⟩ := bind_ok_inv h
  obtain ⟨sl, lose, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  exact .run release remove drop lose

/-- The effect lemma of `Dns::lose_connection`. -/
theorem dns_lose_connection_effect (s s' : Dns L S A C Q P X) (key : U64) :
    Dns.lose_connection s key = ok s' ↔ DnsLoseConnectionRun s key s' :=
  ⟨dns_lose_connection_run_of, dns_lose_connection_of_run⟩

/-- `lose_connection` changes the connections and their count, the output
queue and the lookups only. -/
theorem DnsLoseConnectionRun.same {s s' : Dns L S A C Q P X} {key : U64}
    (run : DnsLoseConnectionRun s key s') :
    ∀ p, p ∉ [DnsPart.connection_count, DnsPart.output, DnsPart.lookups,
      DnsPart.connections] → p.Same s s' := by
  cases run with
  | @run s1 i a q sl release remove drop lose =>
    have h2 : ∀ p, p ∉ [DnsPart.connection_count, DnsPart.output, DnsPart.lookups,
        DnsPart.connections] → p.Same s1
          { s1 with connection_count := i, output := q, lookups := sl, connections := a } := by
      dns_same
    intro p hp
    have h1 := ((dns_release_unsent_effect _ _ _).mp release).same p (by
      intro hm; apply hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      rcases hm with h | h <;> simp only [h, true_or, or_true])
    exact h1.trans (h2 p hp)

end DnsEffect.Lib
