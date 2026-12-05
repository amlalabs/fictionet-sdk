import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Rtt.RttForTest

/-! # `Dns::remember`, the one place proofs read it

`remember` stores `value` as the RTT of the pair `(local, remote)`: the
cache's rows for the pair leave it (`Slots::remove_all` with the key
`rttForKey`); a full cache (`RTT_ROWS` rows) drops its last row in order
(`Slots::remove_at`); the new row `rememberRow` goes first in order
(`Slots::push_front`). `remember_effect` states a run as `RememberRun`; it is
the only proof that unfolds `rtt.Dns.remember`. A run changes the RTT cache
only (`RememberRun.same`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Rtt

variable {L S A C Q P X : Usize}

/-- The cache row `remember` stores for a pair. -/
def rememberRow (loc rem : Endpoint) (value : U64) : Rtt := Rtt.mk loc rem value

theorem rememberRow_local (loc rem : Endpoint) (value : U64) :
    (rememberRow loc rem value).local = loc := rfl

theorem rememberRow_remote (loc rem : Endpoint) (value : U64) :
    (rememberRow loc rem value).remote = rem := rfl

theorem rememberRow_value (loc rem : Endpoint) (value : U64) :
    (rememberRow loc rem value).value = value := rfl

/-- What a run of `remember` did: the pair's rows removed, then, with room,
the new row pushed first; with a full cache, its last row in order removed
before the push. -/
inductive RememberRun (s : Dns L S A C Q P X) (loc rem : Endpoint) (value : U64) :
    Dns L S A C Q P X → Prop
  | fits {s0 s2 : slots.Slots Rtt 1024#usize}
      (clear : slots.Slots.remove_all Rtt.Insts.CoreMarkerCopy
        rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt s.rtts (rttForKey loc rem) = ok s0)
      (room : ¬ s0.count ≥ RTT_ROWS)
      (push : slots.Slots.push_front Rtt.Insts.CoreMarkerCopy s0
        (rememberRow loc rem value) = ok s2) :
      RememberRun s loc rem value { s with rtts := s2 }
  | full {s0 s1 s2 : slots.Slots Rtt 1024#usize} {last : Usize}
      (clear : slots.Slots.remove_all Rtt.Insts.CoreMarkerCopy
        rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt s.rtts (rttForKey loc rem) = ok s0)
      (room : s0.count ≥ RTT_ROWS)
      (back : RTT_ROWS - 1#usize = ok last)
      (drop : slots.Slots.remove_at Rtt.Insts.CoreMarkerCopy s0 last = ok s1)
      (push : slots.Slots.push_front Rtt.Insts.CoreMarkerCopy s1
        (rememberRow loc rem value) = ok s2) :
      RememberRun s loc rem value { s with rtts := s2 }

private theorem remember_of_run {s s' : Dns L S A C Q P X} {loc rem : Endpoint} {value : U64}
    (run : RememberRun s loc rem value s') : rtt.Dns.remember s loc rem value = ok s' := by
  cases run with
  | fits clear room push =>
    unfold rtt.Dns.remember
    simp only [rttForKey, rememberRow] at clear push
    simp only [clear, bind_ok, bind_tc_ok, room, ↓reduceIte, push]
  | full clear room back drop push =>
    unfold rtt.Dns.remember
    simp only [rttForKey, rememberRow] at clear push
    simp only [clear, bind_ok, bind_tc_ok, room, ↓reduceIte, back, drop, push]

private theorem run_of_remember {s s' : Dns L S A C Q P X} {loc rem : Endpoint} {value : U64}
    (h : rtt.Dns.remember s loc rem value = ok s') : RememberRun s loc rem value s' := by
  unfold rtt.Dns.remember at h
  obtain ⟨s0, clear, h⟩ := bind_ok_inv h
  by_cases room : s0.count ≥ RTT_ROWS
  · simp only [room, ↓reduceIte] at h
    obtain ⟨s1, made, h⟩ := bind_ok_inv h
    obtain ⟨last, back, drop⟩ := bind_ok_inv made
    obtain ⟨s2, push, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    exact .full clear room back drop push
  · simp only [room, ↓reduceIte, bind_ok, bind_tc_ok] at h
    obtain ⟨s2, push, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    exact .fits clear room push

/-- The effect lemma of `Dns::remember`. -/
theorem remember_effect (s s' : Dns L S A C Q P X) (loc rem : Endpoint) (value : U64) :
    rtt.Dns.remember s loc rem value = ok s' ↔ RememberRun s loc rem value s' :=
  ⟨run_of_remember, remember_of_run⟩

/-- `remember` changes the RTT cache only. -/
theorem RememberRun.same {s s' : Dns L S A C Q P X} {loc rem : Endpoint} {value : U64}
    (run : RememberRun s loc rem value s') :
    ∀ p, p ∉ [DnsPart.rtts] → p.Same s s' := by
  cases run with
  | fits => dns_same
  | full => dns_same

end DnsEffect.Rtt
