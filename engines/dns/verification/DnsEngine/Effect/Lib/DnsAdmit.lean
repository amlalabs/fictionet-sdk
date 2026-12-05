import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::admit`, the one place proofs read it

`admit` takes a lookup request: a request `lookup::valid` refuses fails at
once with `BadRequest`, one whose deadline has passed fails with `Timeout`
(each by `enqueue` of `Queued::Failed`), and any other begins (`begin`).
`dns_admit_effect` states a run as `DnsAdmitRun`; it is the only proof that
unfolds `Dns.admit`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

variable {L S A C Q P X : Usize}

/-- What a run of `admit` on request `request` did. -/
inductive DnsAdmitRun (s : Dns L S A C Q P X) (request : Lookup S) : Dns L S A C Q P X → Prop
  /-- An invalid request: fails with `BadRequest`. -/
  | invalid {s' : Dns L S A C Q P X}
      (valid : lookup.valid request = ok false)
      (fail : Dns.enqueue s (Queued.Failed request.handle Failure.BadRequest) = ok s') :
      DnsAdmitRun s request s'
  /-- A valid request past its deadline: fails with `Timeout`. -/
  | late {s' : Dns L S A C Q P X}
      (valid : lookup.valid request = ok true)
      (due : request.deadline ≤ s.now)
      (fail : Dns.enqueue s (Queued.Failed request.handle Failure.Timeout) = ok s') :
      DnsAdmitRun s request s'
  /-- A valid request in time: begins. -/
  | begun {s' : Dns L S A C Q P X}
      (valid : lookup.valid request = ok true)
      (due : ¬ request.deadline ≤ s.now)
      (start : Dns.begin s request = ok s') :
      DnsAdmitRun s request s'

private theorem dns_admit_of_run {s s' : Dns L S A C Q P X} {request : Lookup S}
    (run : DnsAdmitRun s request s') : Dns.admit s request = ok s' := by
  cases run with
  | invalid valid fail =>
    unfold Dns.admit
    simp only [valid, bind_ok, bind_tc_ok, Bool.false_eq_true, ↓reduceIte, fail]
  | late valid due fail =>
    unfold Dns.admit
    simp only [valid, bind_ok, bind_tc_ok, ↓reduceIte, due, fail]
  | begun valid due start =>
    unfold Dns.admit
    simp only [valid, bind_ok, bind_tc_ok, ↓reduceIte, due, start]

private theorem dns_admit_run_of {s s' : Dns L S A C Q P X} {request : Lookup S}
    (h : Dns.admit s request = ok s') : DnsAdmitRun s request s' := by
  unfold Dns.admit at h
  obtain ⟨b, valid, h⟩ := bind_ok_inv h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact .invalid valid h
  | true =>
    by_cases due : request.deadline ≤ s.now
    · simp only [↓reduceIte, due] at h
      exact .late valid due h
    · simp only [↓reduceIte, due] at h
      exact .begun valid due h

/-- The effect lemma of `Dns::admit`. -/
theorem dns_admit_effect (s s' : Dns L S A C Q P X) (request : Lookup S) :
    Dns.admit s request = ok s' ↔ DnsAdmitRun s request s' :=
  ⟨dns_admit_run_of, dns_admit_of_run⟩

end DnsEffect.Lib
