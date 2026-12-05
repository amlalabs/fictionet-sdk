import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::clear_queries`, the one place proofs read it

`clear_queries` drops from the output queue the queued queries of the
transmissions of the lookup in slot `slot` (`table::drop_where` with the
lookup itself as the test); a lookup with no transmission leaves the queue
as it is. `clear_queries_effect` states a run as `ClearQueriesRun`; it is the
only proof that unfolds `tick.Dns.clear_queries`. The test it drops by,
`Pending`'s `Test<Queued>` instance, is read through `pending_test_*`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Tick

variable {L S A C Q P X : Usize}

/-- `Pending`'s test on a queued query: whether a transmission of the lookup
has its route and ID (the key `t`). -/
theorem pending_test_query (p : Pending S A) (handle : U64) (route : Route) (id : U16)
    (question : Question) (opt : Option U16) (t : table.Transmission)
    (keyRoute : t.route = route) (keyId : t.id = id) :
    Pending.Insts.Fictionet_engine_dnsTableTestQueued.test p
        (Queued.Query handle route id question opt) =
      table.any table.Transmission.Insts.Fictionet_engine_dnsTableTestAttempt
        p.attempts p.attempt_count t := by
  cases t
  subst keyRoute keyId
  rfl

theorem pending_test_connect (p : Pending S A) (l r : Endpoint) :
    Pending.Insts.Fictionet_engine_dnsTableTestQueued.test p (Queued.Connect l r) = ok false := rfl

theorem pending_test_close (p : Pending S A) (key : U64) :
    Pending.Insts.Fictionet_engine_dnsTableTestQueued.test p (Queued.Close key) = ok false := rfl

theorem pending_test_failed (p : Pending S A) (handle : U64) (why : Failure) :
    Pending.Insts.Fictionet_engine_dnsTableTestQueued.test p (Queued.Failed handle why) =
      ok false := rfl

/-- What a run of `clear_queries` on slot `slot` did: a lookup with no
transmission leaves the resolver as it is; otherwise its queued queries
leave the output queue. -/
inductive ClearQueriesRun (s : Dns L S A C Q P X) (slot : Usize) : Dns L S A C Q P X → Prop
  | none {row : Pending S A}
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (empty : row.attempt_count = 0#usize) :
      ClearQueriesRun s slot s
  | dropped {row : Pending S A} {q : fictionet_core.queue.Queue Queued Q}
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (some : row.attempt_count ≠ 0#usize)
      (drop : table.drop_where (Pending.Insts.Fictionet_engine_dnsTableTestQueued S A)
        s.output row = ok q) :
      ClearQueriesRun s slot { s with output := q }

private theorem clear_of_run {s s' : Dns L S A C Q P X} {slot : Usize}
    (run : ClearQueriesRun s slot s') : tick.Dns.clear_queries s slot = ok s' := by
  cases run with
  | none read empty =>
    unfold tick.Dns.clear_queries
    simp only [read, bind_ok, bind_tc_ok, empty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  | @dropped row q read some drop =>
    unfold tick.Dns.clear_queries
    have hne : (row.attempt_count != 0#usize) = true := by simpa [bne_iff_ne] using some
    simp only [read, bind_ok, bind_tc_ok, hne, ↓reduceIte, drop]

private theorem run_of_clear {s s' : Dns L S A C Q P X} {slot : Usize}
    (h : tick.Dns.clear_queries s slot = ok s') : ClearQueriesRun s slot s' := by
  unfold tick.Dns.clear_queries at h
  obtain ⟨row, read, h⟩ := bind_ok_inv h
  by_cases empty : row.attempt_count = 0#usize
  · simp only [empty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .none read empty
  · have hne : (row.attempt_count != 0#usize) = true := by simpa [bne_iff_ne] using empty
    simp only [hne, ↓reduceIte] at h
    obtain ⟨q, drop, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    exact .dropped read empty drop

/-- The effect lemma of `Dns::clear_queries`. -/
theorem clear_queries_effect (s s' : Dns L S A C Q P X) (slot : Usize) :
    tick.Dns.clear_queries s slot = ok s' ↔ ClearQueriesRun s slot s' :=
  ⟨run_of_clear, clear_of_run⟩

/-- `clear_queries` changes the output queue only. -/
theorem ClearQueriesRun.same {s s' : Dns L S A C Q P X} {slot : Usize}
    (run : ClearQueriesRun s slot s') :
    ∀ p, p ∉ [DnsPart.output] → p.Same s s' := by
  cases run with
  | none => intro p _; exact DnsPart.Same.refl p s
  | dropped => dns_same

end DnsEffect.Tick
