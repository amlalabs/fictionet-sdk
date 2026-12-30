import FictionetEngineDns
import Dns.Spec.Resolver

/-! # When a lookup is over without a reply -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

/-- The result of RFC 1034 5.2.1 and 5.2.3 that a cause of `Output::Failed` stands for. -/
def resultOf : Failure → Dns.Resolver.Result
  | .NameError => .nameError
  | .NoData => .dataNotFound
  | _ => .temporaryFailure

/-- RFC 1035 7.1 and RFC 1123 6.1.3.3: a lookup is over at its deadline, and when its
work is spent and the wait for its last query is over, and not before. It ends then with
a temporary failure, never as absent data (RFC 1034 5.2.3). -/
def EndsInTime (over : lookup.LookupRow → U64 → Result (Option Failure)) : Prop :=
  ∀ (row : lookup.LookupRow) (now : U64), row.state = .Live →
    let spent := row.remaining.val = 0 ∧ row.next.val ≤ now.val
    ∃ r, over row now = ok r ∧
      (r = some .Timeout ↔ row.deadline.val ≤ now.val) ∧
      (r = some .Exhausted ↔ now.val < row.deadline.val ∧ spent) ∧
      (r = none ↔ now.val < row.deadline.val ∧ ¬ spent) ∧
      (∀ why, r = some why →
        Dns.Resolver.TemporaryFailureNotAbsence none (resultOf why)) ∧
      ∀ (limits : Dns.Resolver.RequestLimits) (retries : Nat), retries ≤ limits.retries → spent →
        Dns.Resolver.RetryExhaustionOk limits (limits.work - row.remaining.val) retries false
          r.isNone (r.any fun why => resultOf why = .temporaryFailure)

theorem over_rfc : EndsInTime lookup.over := by
  intro row now live
  by_cases late : row.deadline.val ≤ now.val
  · refine ⟨some .Timeout, by simp [lookup.over, live, late], ?_⟩
    simp [late, resultOf, Dns.Resolver.TemporaryFailureNotAbsence, Nat.not_lt.mpr late]
    exact fun limits retries few _ _ => ⟨Nat.sub_le _ _, few, fun _ _ => ⟨rfl, rfl⟩⟩
  · by_cases spent : row.remaining.val = 0 ∧ row.next.val ≤ now.val
    · refine ⟨some .Exhausted, ?_, ?_⟩
      · simp [lookup.over, live, late, spent, show row.remaining = 0#usize from
          UScalar.eq_of_val_eq spent.1]
      · simp [late, spent, resultOf, Dns.Resolver.TemporaryFailureNotAbsence, Nat.lt_of_not_le late]
        exact fun limits retries few => ⟨le_refl _, few, fun _ _ => ⟨rfl, rfl⟩⟩
    · refine ⟨none, ?_, by simp [late, spent, Nat.lt_of_not_le late]⟩
      have : ¬ (row.remaining = 0#usize ∧ row.next.val ≤ now.val) := fun h =>
        spent ⟨by simp [h.1], h.2⟩
      simp [lookup.over, live, late, this]

end DnsResolver
