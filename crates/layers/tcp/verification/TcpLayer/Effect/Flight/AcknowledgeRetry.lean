import FictionetLayerTcp.Groups.flight_PacketRun_unpack
import Library
import FictionetLayerTcp.Groups.flight_Flight_acknowledge_retry
import FictionetLayerTcp.Groups.flight_Flight_discard_acked_groups_loop

/-! # `Flight::acknowledge_retry`, the one place proofs read it

Advances an active path-MTU retry past `una`: discards acked groups, cancels
the retry when no groups or FIN remain, or when `una ≥ retry_end`, otherwise advances
`retry_at := max(retry_at, una)` and clears `pending_packet_end` if acked.

`flight_acknowledge_retry_effect` states a run as `AcknowledgeRetryRun`. This
is the only file that unfolds `flight.Flight.acknowledge_retry`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `Flight::acknowledge_retry` answers. -/
inductive AcknowledgeRetryRun {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una : U64) : Bool × flight.Flight E → Prop
  /-- All groups discarded and no FIN pending: cancels the retry. -/
  | empty {self1 out : flight.Flight E}
      (discard_ok : flight.Flight.discard_acked_groups eR eM self una = ok self1)
      (is_empty : self1.len = 0#usize ∧ self1.retry_fin = false)
      (cancel_ok : flight.Flight.cancel_retry self1 = ok out) :
      AcknowledgeRetryRun eR eM self una (false, out)
  /-- `una ≥ retry_end`: cancels retry, answers `false`. -/
  | past_end {self1 out : flight.Flight E}
      (discard_ok : flight.Flight.discard_acked_groups eR eM self una = ok self1)
      (has_work : ¬ (self1.len = 0#usize ∧ self1.retry_fin = false))
      (ge_end : una ≥ self1.retry_end)
      (cancel_ok : flight.Flight.cancel_retry self1 = ok out) :
      AcknowledgeRetryRun eR eM self una (false, out)
  /-- Still active and pending packet was acknowledged. -/
  | active_clear_pending {self1 : flight.Flight E} {next_at : U64}
      (discard_ok : flight.Flight.discard_acked_groups eR eM self una = ok self1)
      (has_work : ¬ (self1.len = 0#usize ∧ self1.retry_fin = false))
      (lt_end : ¬ una ≥ self1.retry_end)
      (max_ok : seq.max64 self1.retry_at una = ok next_at)
      (pending_acked : self1.pending_packet_end ≤ una) :
      AcknowledgeRetryRun eR eM self una
        (true, { self1 with retry_at := next_at, pending_packet_end := 0#u64 })
  /-- Still active and pending packet extends past `una`. -/
  | active_keep_pending {self1 : flight.Flight E} {next_at : U64}
      (discard_ok : flight.Flight.discard_acked_groups eR eM self una = ok self1)
      (has_work : ¬ (self1.len = 0#usize ∧ self1.retry_fin = false))
      (lt_end : ¬ una ≥ self1.retry_end)
      (max_ok : seq.max64 self1.retry_at una = ok next_at)
      (pending_live : ¬ self1.pending_packet_end ≤ una) :
      AcknowledgeRetryRun eR eM self una (true, { self1 with retry_at := next_at })

private theorem acknowledge_fin_guard_eq {E α : Type _} (self : flight.Flight E)
    (cancel continue_ : Result α) :
    (if self.len = 0#usize then if self.retry_fin then continue_ else cancel else continue_) =
      if self.len = 0#usize ∧ self.retry_fin = false then cancel else continue_ := by
  by_cases empty : self.len = 0#usize
  · cases self.retry_fin <;> simp [empty]
  · simp [empty]

/-- The effect lemma of `Flight::acknowledge_retry`, the only proof that unfolds it. -/
theorem flight_acknowledge_retry_effect {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una : U64) (out : Bool × flight.Flight E) :
    flight.Flight.acknowledge_retry eR eM self una = ok out ↔
      AcknowledgeRetryRun eR eM self una out := by
  constructor
  · intro h
    unfold flight.Flight.acknowledge_retry at h
    obtain ⟨self1, hdisc, h⟩ := Library.bind_ok_inv h
    rw [acknowledge_fin_guard_eq] at h
    by_cases he : self1.len = 0#usize ∧ self1.retry_fin = false
    · rw [ite_eq_left he] at h
      obtain ⟨self2, hcan, h⟩ := Library.bind_ok_inv h
      cases Library.ok_inj h
      exact .empty hdisc he hcan
    · simp only [he, ↓reduceIte] at h
      by_cases hge : una ≥ self1.retry_end
      · simp only [hge, ↓reduceIte] at h
        obtain ⟨self2, hcan, h⟩ := Library.bind_ok_inv h
        cases Library.ok_inj h
        exact .past_end hdisc he hge hcan
      · simp only [hge, ↓reduceIte] at h
        obtain ⟨na, hmax, h⟩ := Library.bind_ok_inv h
        by_cases hp : self1.pending_packet_end ≤ una
        · simp only [hp, ↓reduceIte] at h
          cases Library.ok_inj h
          exact .active_clear_pending hdisc he hge hmax hp
        · simp only [hp, ↓reduceIte] at h
          cases Library.ok_inj h
          exact .active_keep_pending hdisc he hge hmax hp
  · intro run
    unfold flight.Flight.acknowledge_retry
    match run with
    | .empty (discard_ok := hdisc) (is_empty := he) (cancel_ok := hcan) =>
      rw [hdisc, bind_ok, acknowledge_fin_guard_eq, ite_eq_left he, hcan, bind_ok]
    | .past_end (discard_ok := hdisc) (has_work := he) (ge_end := hge) (cancel_ok := hcan) =>
      rw [hdisc, bind_ok, acknowledge_fin_guard_eq]
      simp only [he, ↓reduceIte, hge, hcan, bind_ok]
    | .active_clear_pending (discard_ok := hdisc) (has_work := he) (lt_end := hlt)
        (max_ok := hmax) (pending_acked := hp) =>
      rw [hdisc, bind_ok, acknowledge_fin_guard_eq]
      simp only [he, ↓reduceIte, hlt, hmax, bind_ok, hp]
    | .active_keep_pending (discard_ok := hdisc) (has_work := he) (lt_end := hlt)
        (max_ok := hmax) (pending_live := hp) =>
      rw [hdisc, bind_ok, acknowledge_fin_guard_eq]
      simp only [he, ↓reduceIte, hlt, hmax, bind_ok, hp]

end TcpEffect
