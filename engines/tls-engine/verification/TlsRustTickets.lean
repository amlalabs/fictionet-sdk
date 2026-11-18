import FictionetEngineTls
import TlsEngineSpec

open Aeneas Aeneas.Std Result
open fictionet_engine_tls.tickets

namespace TlsRust.TicketProofs

/-- RFC 8446 section 4.6.1. A zero-lifetime ticket never reaches the table
or reserves a timer, including when there is no room for another ticket. -/
theorem insert_discards_zero {T : Type} {N : Usize} (cache : Tickets T N)
    (ticket : T) (life : Lifetime) (zero : life.ticket_lifetime_s = 0#u32) :
    Tickets.insert cache ticket life = ok (.Ok false, cache) := by
  simp [Tickets.insert, zero]

def fresh (life : Lifetime) (now : Nat) : Prop :=
  now - life.issued_at_ms.val ≤ min life.ticket_lifetime_s.val 604800 * 1000 ∧
    now - life.authenticated_at_ms.val ≤ life.material_lifetime_ms.val

private theorem after_deadline (life : Lifetime) (now : Nat) :
    ¬ fresh life now ↔
      min (life.issued_at_ms.val + min life.ticket_lifetime_s.val 604800 * 1000)
        (life.authenticated_at_ms.val + life.material_lifetime_ms.val) + 1 ≤ now := by
  unfold fresh
  rw [Nat.min_def]
  split <;> omega

/-- A ticket timer is due exactly when the validity predicate from
`TlsEngine.Step.tick` would remove the ticket at that machine clock time. -/
theorem deadline_agrees (life : Lifetime) : Lifetime.deadline life ⦃ deadline =>
    ∀ now : U64, (∃ d : U64, deadline = some d ∧ d.val ≤ now.val) ↔ ¬ fresh life now.val ⦄ := by
  unfold Lifetime.deadline
  step*
  all_goals intro now
  all_goals have clockBound : now.val ≤ U64.rMax := now.hrBounds
  all_goals rw [after_deadline]
  all_goals simp_all [U64.rMax, Nat.min_def]
  all_goals omega

def exampleLifetime : Lifetime := ⟨100#u64, 2#u32, 100#u64, 9000#u64⟩

/-- Run the translated deadline calculation for a ticket valid through
millisecond 2100. The next millisecond is the first expiration. -/
theorem deadline_witness : ∃ d : U64,
    Lifetime.deadline exampleLifetime = ok (some d) ∧ d.val = 2101 := by
  have run := deadline_agrees exampleLifetime
  cases evaluated : Lifetime.deadline exampleLifetime with
  | ret deadline =>
    have contract : ∀ now : U64, (∃ d : U64, deadline = some d ∧ d.val ≤ now.val) ↔
        ¬ fresh exampleLifetime now.val := by simpa [evaluated] using run
    obtain ⟨d, present, atMost⟩ := (contract 2101#u64).mpr (by unfold fresh exampleLifetime; decide)
    have later : 2100 < d.val := by
      by_contra! early
      exact ((contract 2100#u64).mp ⟨d, present, early⟩)
        (by unfold fresh exampleLifetime; decide)
    refine ⟨d, by simp [present], ?_⟩
    change d.val ≤ 2101 at atMost
    omega
  | vis _ _ => simp_all
  | div => simp_all

end TlsRust.TicketProofs
