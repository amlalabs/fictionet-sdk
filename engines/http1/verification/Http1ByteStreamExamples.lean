module

import all Http1ByteStream
import Http1ByteStreamFacts

/-! Executed boundary examples for RFC 9112 2.2, 8, 9.1, 9.5, 9.6 and
9.8. No HTTP payload is distinguished by the provider. These examples use
arbitrary delivery cuts and a full storage budget, with no artificial peer
refusal. Each token belongs to exactly one connection incarnation. -/

open Aeneas.Std
open HttpSpec.ByteStream

namespace HttpSpec.ByteStream.Examples

private def payload : Bytes := [⟨65⟩, ⟨66⟩, ⟨67⟩]
private def first : Lease := ⟨17, 0⟩
private def second : Lease := ⟨17, 1⟩
private def third : Lease := ⟨17, 2⟩
private def empty : Direction := initial 17 3
private def reserved : Direction := { empty with grant := some (first, 3), nextLease := 1 }
private def written : Direction :=
  { reserved with grant := none, pending := payload, accepted := payload }
private def finished : Direction := { written with sealed := true }
private def one : Direction :=
  { finished with
    pending := payload.drop 1, held := some (second, payload.take 1)
    nextLease := 2, delivered := payload.take 1 }
private def released : Direction := { one with held := none }
private def rest : Direction :=
  { released with
    pending := [], held := some (third, payload.drop 1), nextLease := 3
    delivered := payload }
private def ended : Direction := { rest with observedEnd := some .normal }

theorem fragmented_run : Run empty
    [(.grant 3, .granted first 3), (.write first payload, .written),
     (.finish, .finished), (.data 1, .data second (payload.take 1)),
     (.release second, .released), (.data 2, .data third (payload.drop 1)),
     (.pollEnd, .ended .normal)] ended := by
  apply Run.cons (Step.grant empty 3 rfl rfl rfl (by decide) (by decide) (by decide))
  apply Run.cons (Step.write reserved first 3 payload rfl rfl rfl (by decide) (by decide))
  apply Run.cons (Step.finish written)
  apply Run.cons (Step.data finished 1 rfl rfl rfl (by decide) (by decide) (by decide))
  apply Run.cons (Step.release one second (payload.take 1) rfl)
  apply Run.cons (Step.data released 2 rfl rfl rfl (by decide) (by decide) (by decide))
  exact Run.cons (Step.cleanEnd rest rfl rfl rfl rfl) (Run.nil ended)

theorem fragmented_safe : Safe ended := run_safe (initial_safe 17 3) fragmented_run

/-- A receive lease remains charged even after clean EOF. -/
theorem end_does_not_release : charged ended = 2 ∧ ¬ Retired ended := by
  unfold Retired
  decide

theorem final_release : ∃ e, Step ended (.release third) .released e ∧ Retired e := by
  refine ⟨{ ended with held := none }, Step.release ended third (payload.drop 1) rfl, ?_⟩
  unfold Retired
  decide

/-- Local full storage blocks another grant without accusing the peer. -/
theorem full_blocks_grant : ¬ ∃ o e, Step written (.grant 1) o e := by
  rintro ⟨o, e, h⟩
  cases h
  contradiction

theorem cannot_write_without_grant : ¬ ∃ o e, Step empty (.write first payload) o e := by
  rintro ⟨o, e, h⟩
  cases h <;> contradiction

theorem cannot_exceed_grant :
    ¬ ∃ o e, Step reserved (.write first (payload ++ payload)) o e := by
  rintro ⟨o, e, h⟩
  cases h <;> simp_all [reserved, empty, initial, payload]
  omega

theorem cannot_end_a_pending_prefix : ¬ ∃ e, Step finished .pollEnd (.ended .normal) e := by
  rintro ⟨e, h⟩
  cases h
  contradiction

theorem cannot_reuse_receive_lease : ¬ ∃ o e, Step released (.release second) o e := by
  rintro ⟨o, e, h⟩
  cases h
  contradiction

theorem wrong_incarnation_is_not_released :
    ¬ ∃ o e, Step one (.release ⟨18, 1⟩) o e := by
  rintro ⟨o, e, h⟩
  cases h; simp_all [one, second]

/-- Shutdown can race an issued write grant; returning it does not send bytes. -/
theorem late_write_returns :
    Step { reserved with sealed := true } (.write first payload) .returned
      { reserved with sealed := true, grant := none } :=
  Step.lateWrite _ first 3 payload rfl (Or.inl rfl)

theorem sealed_cannot_publish :
    ¬ ∃ e, Step { reserved with sealed := true } (.write first payload) .written e := by
  rintro ⟨e, h⟩
  cases h
  contradiction

private def failed : Direction :=
  { one with failure := some .truncated, pending := [], abandoned := payload.drop 1 }

/-- TLS truncation abandons an undelivered suffix and keeps the owned prefix. -/
theorem failure_preserves_prefix : Step one (.fail .truncated) .failed failed :=
  Step.fail one .truncated rfl

theorem failure_is_not_clean : ¬ ∃ e, Step failed .pollEnd (.ended .normal) e := by
  rintro ⟨e, h⟩
  cases h
  contradiction

theorem failure_keeps_lease : charged failed = 1 ∧ failed.delivered = payload.take 1 := by
  exact ⟨by decide, rfl⟩

theorem failure_keeps_prior_end : ∃ e,
    Step ended (.fail .reset) .failed e ∧ e.observedEnd = some .normal := by
  exact ⟨_, Step.fail ended .reset rfl, rfl⟩

/-- The reverse direction can still send after a forward FIN. -/
theorem duplex_after_fin : PairStep ⟨finished, initial 18 3⟩ false (.grant 3)
    (.granted ⟨18, 0⟩ 3)
    ⟨finished, { initial 18 3 with grant := some (⟨18, 0⟩, 3), nextLease := 1 }⟩ :=
  .reverse (by intro cause h; cases h)
    (Step.grant _ 3 rfl rfl rfl (by decide) (by decide) (by decide))

/-- Exhausting the checked numbering cannot reuse the first token. -/
theorem exhausted_does_not_wrap :
    evaluate { empty with nextLease := leaseLimit } (.grant 1) = none := by
  simp [evaluate]

theorem exhaustion_can_close : ∃ e,
    Step { empty with nextLease := leaseLimit } (.fail .resources) .failed e ∧
    e.sealed = true ∧ e.failure = some .resources := by
  exact ⟨_, Step.fail _ .resources rfl, rfl, rfl⟩

#print axioms fragmented_run
#print axioms fragmented_safe
#print axioms final_release
#print axioms full_blocks_grant
#print axioms cannot_exceed_grant
#print axioms cannot_end_a_pending_prefix
#print axioms wrong_incarnation_is_not_released
#print axioms late_write_returns
#print axioms failure_preserves_prefix
#print axioms failure_is_not_clean
#print axioms failure_keeps_prior_end
#print axioms duplex_after_fin
#print axioms exhausted_does_not_wrap
#print axioms exhaustion_can_close

end HttpSpec.ByteStream.Examples
