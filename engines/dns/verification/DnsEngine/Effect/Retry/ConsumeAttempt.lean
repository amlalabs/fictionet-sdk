import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.WithRow
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::consume_attempt`, the one place proofs read it

`consume_attempt` removes from the lookup in slot `slot` its transmissions
with the answered route and ID (`table::remove` with the key
`consumeAttemptKey`), and writes the row back with the transmissions left
(`consumeAttemptRow`). `consume_attempt_effect` states a run as
`ConsumeAttemptRun`; it is the only proof that unfolds
`retry.Dns.consume_attempt`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Retry

variable {L S A C Q P X : Usize}

/-- The key `consume_attempt` removes transmissions by: the route and ID of
the reply. -/
def consumeAttemptKey (route : Route) (id : U16) : table.Transmission :=
  table.Transmission.mk route id

theorem consumeAttemptKey_route (route : Route) (id : U16) :
    (consumeAttemptKey route id).route = route := rfl

theorem consumeAttemptKey_id (route : Route) (id : U16) :
    (consumeAttemptKey route id).id = id := rfl

/-- The lookup row with the transmissions left after the removal. -/
def consumeAttemptRow (row : Pending S A) (attempts : Array Attempt A) (count : Usize) :
    Pending S A :=
  { row with attempts := attempts, attempt_count := count }

/-- What a run of `consume_attempt` did: the row read, its transmissions for
the key removed, the row written back. -/
inductive ConsumeAttemptRun (s : Dns L S A C Q P X) (slot : Usize) (route : Route) (id : U16) :
    Dns L S A C Q P X → Prop
  | run {row : Pending S A} {count : Usize} {attempts : Array Attempt A}
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (remove : table.remove Attempt.Insts.CoreMarkerCopy
        table.Transmission.Insts.Fictionet_engine_dnsTableTestAttempt
        row.attempts row.attempt_count (consumeAttemptKey route id) = ok (count, attempts)) :
      ConsumeAttemptRun s slot route id (withRow s slot (consumeAttemptRow row attempts count))

private theorem consume_attempt_of_run {s s' : Dns L S A C Q P X} {slot : Usize}
    {route : Route} {id : U16} (run : ConsumeAttemptRun s slot route id s') :
    retry.Dns.consume_attempt s slot route id = ok s' := by
  cases run with
  | run read remove =>
    unfold retry.Dns.consume_attempt
    simp only [consumeAttemptKey] at remove
    rw [rows_index_mut s slot _ read]
    simp only [bind_ok, bind_tc_ok, uncurry_apply_pair, remove]
    rfl

private theorem run_of_consume_attempt {s s' : Dns L S A C Q P X} {slot : Usize}
    {route : Route} {id : U16} (h : retry.Dns.consume_attempt s slot route id = ok s') :
    ConsumeAttemptRun s slot route id s' := by
  unfold retry.Dns.consume_attempt at h
  obtain ⟨⟨row0, back⟩, hmut, h⟩ := bind_ok_inv h
  obtain ⟨row, read, hmut⟩ := bind_ok_inv hmut
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmut)
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨count, attempts⟩, remove, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  rw [← ok_inj h]
  exact .run read remove

/-- The effect lemma of `Dns::consume_attempt`. -/
theorem consume_attempt_effect (s s' : Dns L S A C Q P X) (slot : Usize) (route : Route)
    (id : U16) :
    retry.Dns.consume_attempt s slot route id = ok s' ↔ ConsumeAttemptRun s slot route id s' :=
  ⟨run_of_consume_attempt, consume_attempt_of_run⟩

/-- `consume_attempt` changes the `lookups` part only. -/
theorem ConsumeAttemptRun.same {s s' : Dns L S A C Q P X} {slot : Usize} {route : Route}
    {id : U16} (run : ConsumeAttemptRun s slot route id s') :
    ∀ p, p ∉ [DnsPart.lookups] → p.Same s s' := by
  cases run with
  | run => exact withRow_same s slot _

theorem consumeAttemptRow_attempts (row : Pending S A) (attempts : Array Attempt A)
    (count : Usize) : (consumeAttemptRow row attempts count).attempts = attempts := rfl

theorem consumeAttemptRow_attempt_count (row : Pending S A) (attempts : Array Attempt A)
    (count : Usize) : (consumeAttemptRow row attempts count).attempt_count = count := rfl

/-- The row keeps every part but its transmissions. -/
theorem consumeAttemptRow_same (row : Pending S A) (attempts : Array Attempt A) (count : Usize) :
    ∀ k, k ∉ [PendingPart.attempts, PendingPart.attempt_count] →
      k.Same row (consumeAttemptRow row attempts count) := by
  unfold consumeAttemptRow; pending_same

end DnsEffect.Retry
