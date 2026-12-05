import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.WithRow
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::restart`, the one place proofs read it

`restart` starts a retry of the lookup in slot `slot`: its queued queries
leave the queue (`clear_queries`), and its row has no transmission in flight
and is due now (`restarted`). `restart_effect` states a run as
`RestartRun`; it is the only proof that unfolds `retry.Dns.restart`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Retry

variable {L S A C Q P X : Usize}

/-- A lookup row restarted at `now`: no transmission, due at `now`. -/
def restarted (row : Pending S A) (now : U64) : Pending S A :=
  { row with attempt_count := 0#usize, next := now }

/-- What a run of `restart` on slot `slot` did: `clear_queries`, then the
row read back and written as `restarted` at the clock. -/
inductive RestartRun (s : Dns L S A C Q P X) (slot : Usize) : Dns L S A C Q P X → Prop
  | run {s1 : Dns L S A C Q P X} {row : Pending S A}
      (clear : tick.Dns.clear_queries s slot = ok s1)
      (read : Array.index_usize s1.lookups.rows slot = ok row) :
      RestartRun s slot (withRow s1 slot (restarted row s1.now))

private theorem restart_of_run {s s' : Dns L S A C Q P X} {slot : Usize}
    (run : RestartRun s slot s') : retry.Dns.restart s slot = ok s' := by
  cases run with
  | run clear read =>
    unfold retry.Dns.restart
    rw [clear, bind_ok, rows_index_mut _ slot _ read]
    simp only [bind_ok, bind_tc_ok]
    rfl

private theorem run_of_restart {s s' : Dns L S A C Q P X} {slot : Usize}
    (h : retry.Dns.restart s slot = ok s') : RestartRun s slot s' := by
  unfold retry.Dns.restart at h
  obtain ⟨s1, clear, h⟩ := bind_ok_inv h
  obtain ⟨⟨row0, back⟩, hmut, h⟩ := bind_ok_inv h
  obtain ⟨row, read, hmut⟩ := bind_ok_inv hmut
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmut)
  rw [← ok_inj h]
  exact .run clear read

/-- The effect lemma of `Dns::restart`. -/
theorem restart_effect (s s' : Dns L S A C Q P X) (slot : Usize) :
    retry.Dns.restart s slot = ok s' ↔ RestartRun s slot s' :=
  ⟨run_of_restart, restart_of_run⟩

/-- The restarted row: no transmission, due at `now`, the rest kept. -/
theorem restarted_attempt_count (row : Pending S A) (now : U64) :
    (restarted row now).attempt_count = 0#usize := rfl

theorem restarted_next (row : Pending S A) (now : U64) : (restarted row now).next = now := rfl

theorem restarted_same (row : Pending S A) (now : U64) :
    ∀ k, k ∉ [PendingPart.attempt_count, PendingPart.next] → k.Same row (restarted row now) := by
  unfold restarted; pending_same

end DnsEffect.Retry
