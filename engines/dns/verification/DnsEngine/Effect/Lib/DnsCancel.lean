import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::cancel`, the one place proofs read it

`cancel` removes the lookup with handle `handle` (`lookup::remove_handle`,
which answers the credits the lookup still held). With credits held, they
are given back and the lookup's queued queries leave the output queue
(`table::drop_where` by `QueryOf`); with none, every queued output the
handle owns leaves it (`OwnedBy`). `dns_cancel_effect` states a run as
`DnsCancelRun`; it is the only proof that unfolds `Dns.cancel`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

variable {L S A C Q P X : Usize}

/-- What a run of `cancel` on handle `handle` did. -/
inductive DnsCancelRun (s : Dns L S A C Q P X) (handle : U64) : Dns L S A C Q P X → Prop
  | refunded {credits c : U64} {sl : slots.Slots (Pending S A) L}
      {q : fictionet_core.queue.Queue Queued Q}
      (remove : lookup.remove_handle s.lookups handle = ok (credits, sl))
      (held : credits > 0#u64)
      (refund : s.client_credits - credits = ok c)
      (drop : table.drop_where table.QueryOf.Insts.Fictionet_engine_dnsTableTestQueued
        s.output handle = ok q) :
      DnsCancelRun s handle { s with client_credits := c, output := q, lookups := sl }
  | owned {credits : U64} {sl : slots.Slots (Pending S A) L}
      {q : fictionet_core.queue.Queue Queued Q}
      (remove : lookup.remove_handle s.lookups handle = ok (credits, sl))
      (none : ¬ credits > 0#u64)
      (drop : table.drop_where table.OwnedBy.Insts.Fictionet_engine_dnsTableTestQueued
        s.output handle = ok q) :
      DnsCancelRun s handle { s with output := q, lookups := sl }

private theorem dns_cancel_of_run {s s' : Dns L S A C Q P X} {handle : U64}
    (run : DnsCancelRun s handle s') : Dns.cancel s handle = ok s' := by
  cases run with
  | refunded remove held refund drop =>
    unfold Dns.cancel
    rw [remove]
    simp only [bind_ok, bind_tc_ok, uncurry_apply_pair, held, ↓reduceIte, refund, drop]
  | owned remove none drop =>
    unfold Dns.cancel
    rw [remove]
    simp only [bind_ok, bind_tc_ok, uncurry_apply_pair, none, ↓reduceIte, drop]

private theorem dns_cancel_run_of {s s' : Dns L S A C Q P X} {handle : U64}
    (h : Dns.cancel s handle = ok s') : DnsCancelRun s handle s' := by
  unfold Dns.cancel at h
  obtain ⟨⟨credits, sl⟩, remove, h⟩ := bind_ok_inv h
  by_cases held : credits > 0#u64
  · simp only [uncurry_apply_pair, held, ↓reduceIte] at h
    obtain ⟨c, refund, h⟩ := bind_ok_inv h
    obtain ⟨q, drop, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    exact .refunded remove held refund drop
  · simp only [uncurry_apply_pair, held, ↓reduceIte] at h
    obtain ⟨q, drop, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    exact .owned remove held drop

/-- The effect lemma of `Dns::cancel`. -/
theorem dns_cancel_effect (s s' : Dns L S A C Q P X) (handle : U64) :
    Dns.cancel s handle = ok s' ↔ DnsCancelRun s handle s' :=
  ⟨dns_cancel_run_of, dns_cancel_of_run⟩

/-- `cancel` changes the credits, the output queue and the lookups only. -/
theorem DnsCancelRun.same {s s' : Dns L S A C Q P X} {handle : U64}
    (run : DnsCancelRun s handle s') :
    ∀ p, p ∉ [DnsPart.client_credits, DnsPart.output, DnsPart.lookups] → p.Same s s' := by
  cases run with
  | refunded => dns_same
  | owned => dns_same

end DnsEffect.Lib
