import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::outstanding`, the one place proofs read it

`outstanding` says whether the TCP connection with key `key` still has work:
a lookup with a transmission on it (`Slots::any` with the `OnTcp` test), or
else a queued output that uses it (`table::queue_any` with the `Uses` test,
which cycles the output queue and answers it). `outstanding_effect` states a
run as `OutstandingRun`; it is the only proof that unfolds
`wake.Dns.outstanding`. A run changes the output queue only
(`OutstandingRun.same`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Wake

variable {L S A C Q P X : Usize}

/-- What a run of `outstanding` for key `key` answered, with the resolver
after it. -/
inductive OutstandingRun (s : Dns L S A C Q P X) (key : U64) : Bool × Dns L S A C Q P X → Prop
  | lookup
      (any : slots.Slots.any (Pending.Insts.CoreMarkerCopy S A)
        (table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending S A) s.lookups key = ok true) :
      OutstandingRun s key (true, s)
  | queued {b : Bool} {q : fictionet_core.queue.Queue Queued Q}
      (any : slots.Slots.any (Pending.Insts.CoreMarkerCopy S A)
        (table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending S A) s.lookups key = ok false)
      (scan : table.queue_any table.Uses.Insts.Fictionet_engine_dnsTableTestQueued
        s.output key = ok (b, q)) :
      OutstandingRun s key (b, { s with output := q })

private theorem outstanding_of_run {s : Dns L S A C Q P X} {key : U64}
    {r : Bool × Dns L S A C Q P X} (run : OutstandingRun s key r) :
    wake.Dns.outstanding s key = ok r := by
  cases run with
  | lookup any =>
    unfold wake.Dns.outstanding
    simp only [any, bind_ok, bind_tc_ok, ↓reduceIte]
  | queued any scan =>
    unfold wake.Dns.outstanding
    simp only [any, bind_ok, bind_tc_ok, Bool.false_eq_true, ↓reduceIte, scan,
      uncurry_apply_pair]

private theorem run_of_outstanding {s : Dns L S A C Q P X} {key : U64}
    {r : Bool × Dns L S A C Q P X} (h : wake.Dns.outstanding s key = ok r) :
    OutstandingRun s key r := by
  unfold wake.Dns.outstanding at h
  obtain ⟨a, any, h⟩ := bind_ok_inv h
  cases a with
  | true =>
    simp only [↓reduceIte] at h
    rw [← ok_inj h]
    exact .lookup any
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨b, q⟩, scan, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    rw [← ok_inj h]
    exact .queued any scan

/-- The effect lemma of `Dns::outstanding`. -/
theorem outstanding_effect (s : Dns L S A C Q P X) (key : U64) (r : Bool × Dns L S A C Q P X) :
    wake.Dns.outstanding s key = ok r ↔ OutstandingRun s key r :=
  ⟨run_of_outstanding, outstanding_of_run⟩

/-- `outstanding` changes the output queue only. -/
theorem OutstandingRun.same {s : Dns L S A C Q P X} {key : U64}
    {r : Bool × Dns L S A C Q P X} (run : OutstandingRun s key r) :
    ∀ p, p ∉ [DnsPart.output] → p.Same s r.2 := by
  cases run with
  | lookup => intro p _; exact DnsPart.Same.refl p s
  | queued => dns_same

end DnsEffect.Wake
