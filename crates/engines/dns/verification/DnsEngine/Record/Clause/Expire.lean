import FictionetEngineDns
import Dns.Spec.Resolver

/-! # What `expire_exhausted_rfc` states, by name

`ExpireStopped` names the parts of `DnsEngineRetry.expire_exhausted_rfc`'s
conclusion, and `expire_stopped_iff` says it is that conjunction. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineRetry

variable {L S A C Q P X : Std.Usize}

/-- The `Dns.Resolver.Result` a failure `why` reports. -/
def failResult : fictionet_engine_dns.Failure → Dns.Resolver.Result
  | .NoData => .dataNotFound
  | .NameError => .nameError
  | _ => .temporaryFailure

/-- What `expire_exhausted_rfc` states of the stop, by name: `expire` stops
with `s0'`, which is `finish` with `why`, and the result meets
`Dns.Resolver.RetryExhaustionOk` for `used` units of work and
`Dns.Resolver.TemporaryFailureNotAbsence`. -/
structure ExpireStopped (s0 s0' : Dns L S A C Q P X) (at_ : Std.Usize) (lim : Dns.Resolver.RequestLimits)
    (used retries : Nat) (stopped : Bool) (why : fictionet_engine_dns.Failure) : Prop where
  /-- `expire` answered `stopped` and `s0'`. -/
  expire : tick.Dns.expire s0 at_ = ok (stopped, s0')
  /-- `s0'` is `finish` with `why`. -/
  finish : tick.Dns.finish s0 at_ why = ok s0'
  /-- The stop meets `RetryExhaustionOk`. -/
  exhaustion : Dns.Resolver.RetryExhaustionOk lim used retries false (!stopped)
    (decide (failResult why = .temporaryFailure))
  /-- The result reports no absence. -/
  not_absence : Dns.Resolver.TemporaryFailureNotAbsence none (failResult why)

/-- `ExpireStopped` is the conjunction `expire_exhausted_rfc` states. -/
theorem expire_stopped_iff {self self' : Dns L S A C Q P X} {at_ : Std.Usize}
    {lim : Dns.Resolver.RequestLimits} {used retries : Nat} {stopped : Bool}
    {why : fictionet_engine_dns.Failure} :
    (tick.Dns.expire self at_ = ok (stopped, self') ∧ tick.Dns.finish self at_ why = ok self' ∧
      Dns.Resolver.RetryExhaustionOk lim used retries false (!stopped)
        (decide ((match (generalizing := false) why with
          | .NoData => Dns.Resolver.Result.dataNotFound
          | .NameError => Dns.Resolver.Result.nameError
          | _ => Dns.Resolver.Result.temporaryFailure) = .temporaryFailure)) ∧
      Dns.Resolver.TemporaryFailureNotAbsence none
        (match (generalizing := false) why with
          | .NoData => Dns.Resolver.Result.dataNotFound
          | .NameError => Dns.Resolver.Result.nameError
          | _ => Dns.Resolver.Result.temporaryFailure)) ↔
      ExpireStopped self self' at_ lim used retries stopped why := by
  constructor
  · rintro ⟨expire, finish, exhaustion, not_absence⟩
    exact { expire, finish, exhaustion, not_absence }
  · intro h
    exact ⟨h.expire, h.finish, h.exhaustion, h.not_absence⟩

end DnsEngineRetry
