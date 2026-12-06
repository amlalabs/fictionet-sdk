import FictionetEngineDns
import Dns.Spec.Resolver
import DnsEngine.Effect.Table.Any
import DnsEngine.Effect.Tick.Expire
import DnsEngine.Record.Clause.Expire

/-! # `tick::Dns::expire` against `rfc/dns`

* `expire_waits_in_flight_rfc`: a lookup out of work whose last reply is
  still in flight and whose deadline has not passed waits (RFC 1035 7.1).
* `expire_exhausted_rfc`: a lookup out of work whose wait has elapsed ends
  with a temporary failure that meets `Dns.Resolver.RetryExhaustionOk` and
  `Dns.Resolver.TemporaryFailureNotAbsence` (RFC 1035 7.1, RFC 1123 6.1.3.3,
  RFC 1034 5.2.3). The proof builds the statement through `ExpireStopped`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineRetry

variable {L S A C Q P X : Std.Usize}

/-- RFC 1035 7.1: when a lookup's work counter has reached 0 (`remaining = 0`,
having used all `lim.work` units of `Dns.Resolver.RequestLimits`) after its last
transmission, while `self.now < row.next` (the reply to its last send is still in
flight) and `self.now < row.request.deadline`, `tick::Dns::expire` returns
`(false, self)` and waits for the in-flight reply instead of exhausting the
lookup prematurely. -/
theorem expire_waits_in_flight_rfc
    (self : Dns L S A C Q P X) (at_ : Std.Usize) (slot : Std.Usize)
    (lim : Dns.Resolver.RequestLimits)
    (hlim : lim.work = self.config.work_limit.val)
    (hslot_eq : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) self.lookups at_ = ok slot)
    (hslot_lt : slot.val < L.val)
    (hrem : (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).remaining = 0#u32)
    (hwait : self.now.val < (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).next.val)
    (hdl : self.now.val < (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).request.deadline.val) :
    tick.Dns.expire self at_ = ok (false, self) ∧
      self.config.work_limit.val -
        (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).remaining.val =
        lim.work := by
  have hnslot : ¬ (slot >= L) := by scalar_tac
  have hidx := DnsEffect.Table.index_live self.lookups.rows slot hslot_lt
  have hndl : ¬ ((self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).request.deadline <= self.now) := by
    scalar_tac
  have hnnxt : ¬ ((self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).next <= self.now) := by
    scalar_tac
  refine ⟨(DnsEffect.Tick.expire_effect _ _ _ _).mpr
    (.kept hslot_eq hnslot hidx hndl (fun h => hnnxt h.2)), ?_⟩
  simp [hrem, hlim]

/-- RFC 1035 7.1, RFC 1123 6.1.3.3, RFC 1034 5.2.3: when a lookup's work
counter reaches zero (`remaining = 0`) and its wait timer has elapsed
(`row.next ≤ self.now`), `tick::Dns::expire` stops the lookup (`stopped = true`)
and finishes it with `Failure.Timeout` or `Failure.Exhausted` (the actual failure
`why` passed to `tick::Dns::finish`), whose `Dns.Resolver.Result` meets
`Dns.Resolver.RetryExhaustionOk` (for the engine's configured `work_limit` and
`retry_limit`) and `Dns.Resolver.TemporaryFailureNotAbsence`. -/
theorem expire_exhausted_rfc
    (self : Dns L S A C Q P X) (at_ : Std.Usize) (slot : Std.Usize)
    (retries : Nat)
    (hwork_pos : 0 < self.config.work_limit.val)
    (hret_two : 2 ≤ self.config.retry_limit.val)
    (hslot_eq : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) self.lookups at_ = ok slot)
    (hslot_lt : slot.val < L.val)
    (hrem : (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).remaining = 0#u32)
    (hdue : (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).next.val ≤ self.now.val)
    (hret : retries ≤ self.config.retry_limit.val)
    (hfin : ∀ why, ∃ s', tick.Dns.finish self at_ why = ok s') :
    ∃ stopped why self', tick.Dns.expire self at_ = ok (stopped, self') ∧
      tick.Dns.finish self at_ why = ok self' ∧
      Dns.Resolver.RetryExhaustionOk
        ⟨self.config.work_limit.val, self.config.retry_limit.val, hwork_pos, hret_two⟩
        (self.config.work_limit.val -
          (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).remaining.val)
        retries false (!stopped)
        (decide ((match why with
          | .NoData => Dns.Resolver.Result.dataNotFound
          | .NameError => Dns.Resolver.Result.nameError
          | _ => Dns.Resolver.Result.temporaryFailure) = .temporaryFailure)) ∧
      Dns.Resolver.TemporaryFailureNotAbsence none
        (match why with
          | .NoData => Dns.Resolver.Result.dataNotFound
          | .NameError => Dns.Resolver.Result.nameError
          | _ => Dns.Resolver.Result.temporaryFailure) := by
  have hnslot : ¬ (slot >= L) := by scalar_tac
  have hidx := DnsEffect.Table.index_live self.lookups.rows slot hslot_lt
  have hnxt : (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).next <= self.now := by
    scalar_tac
  by_cases hdl : (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).request.deadline <= self.now
  · obtain ⟨s', hs'⟩ := hfin .Timeout
    refine ⟨true, .Timeout, s', expire_stopped_iff.mpr
      { expire := (DnsEffect.Tick.expire_effect _ _ _ _).mpr (.timeout hslot_eq hnslot hidx hdl hs'),
        finish := hs', exhaustion := ?_, not_absence := fun _ => ⟨by decide, by decide⟩ }⟩
    simp only [hrem, show (0#u32).val = 0 from rfl, Nat.sub_zero]
    exact ⟨Nat.le_refl _, hret, fun _ _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨s', hs'⟩ := hfin .Exhausted
    refine ⟨true, .Exhausted, s', expire_stopped_iff.mpr
      { expire := (DnsEffect.Tick.expire_effect _ _ _ _).mpr
          (.exhausted hslot_eq hnslot hidx hdl hrem hnxt hs'),
        finish := hs', exhaustion := ?_, not_absence := fun _ => ⟨by decide, by decide⟩ }⟩
    simp only [hrem, show (0#u32).val = 0 from rfl, Nat.sub_zero]
    exact ⟨Nat.le_refl _, hret, fun _ _ => ⟨rfl, rfl⟩⟩

end DnsEngineRetry
