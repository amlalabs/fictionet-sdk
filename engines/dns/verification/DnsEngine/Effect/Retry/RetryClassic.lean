import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.WithRow
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::retry_classic`, the one place proofs read it

`retry_classic` (`retryClassic`, RFC 6891 section 6.2.2) asks again without
OPT in a new round: `restart`, the row written as `classic` (no OPT, round
emptied, no preferred server), then `spend`. `retry_classic_effect` states a
run as `RetryClassicRun`; it is the only proof that unfolds
`retry.Dns.retry_classic`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Retry

variable {L S A C Q P X : Usize}

/-- A lookup row asking again without OPT, in a new round, with no
preferred server. -/
def classic (row : Pending S A) : Pending S A :=
  { row with round_count := 0#usize, edns := false, preferred := none }

/-- What a run of `retry_classic` on slot `slot` did. -/
inductive RetryClassicRun (s : Dns L S A C Q P X) (slot : Usize) : Dns L S A C Q P X → Prop
  | run {s1 s' : Dns L S A C Q P X} {row : Pending S A}
      (restart : retry.Dns.restart s slot = ok s1)
      (read : Array.index_usize s1.lookups.rows slot = ok row)
      (spend : retry.Dns.spend (withRow s1 slot (classic row)) slot = ok s') :
      RetryClassicRun s slot s'

private theorem retry_classic_of_run {s s' : Dns L S A C Q P X} {slot : Usize}
    (run : RetryClassicRun s slot s') : retry.Dns.retry_classic s slot = ok s' := by
  cases run with
  | run restart read spend =>
    unfold retry.Dns.retry_classic
    rw [restart, bind_ok, rows_index_mut _ slot _ read]
    simp only [bind_ok, bind_tc_ok]
    exact spend

private theorem run_of_retry_classic {s s' : Dns L S A C Q P X} {slot : Usize}
    (h : retry.Dns.retry_classic s slot = ok s') : RetryClassicRun s slot s' := by
  unfold retry.Dns.retry_classic at h
  obtain ⟨s1, restart, h⟩ := bind_ok_inv h
  obtain ⟨⟨row0, back⟩, hmut, h⟩ := bind_ok_inv h
  obtain ⟨row, read, hmut⟩ := bind_ok_inv hmut
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmut)
  exact .run restart read h

/-- The effect lemma of `Dns::retry_classic`. -/
theorem retry_classic_effect (s s' : Dns L S A C Q P X) (slot : Usize) :
    retry.Dns.retry_classic s slot = ok s' ↔ RetryClassicRun s slot s' :=
  ⟨run_of_retry_classic, retry_classic_of_run⟩

theorem classic_edns (row : Pending S A) : (classic row).edns = false := rfl

theorem classic_round_count (row : Pending S A) : (classic row).round_count = 0#usize := rfl

theorem classic_preferred (row : Pending S A) : (classic row).preferred = none := rfl

theorem classic_same (row : Pending S A) :
    ∀ k, k ∉ [PendingPart.round_count, PendingPart.edns, PendingPart.preferred] →
      k.Same row (classic row) := by
  unfold classic; pending_same

end DnsEffect.Retry
