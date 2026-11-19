import TcpEngineRefines.Timers.Later

/-! # The RTO the engine schedules with (RFC 6298 sections 2.2 to 2.5)

`rto_spec`: `Tcb::rto` is the spec's RTO up to `far` (2^63 ms), for every
estimator state. Core's estimator holds the RTO up to `2^64`
(`RttRel.rto`); `Tcb::rto` cuts it at `FAR`.

`later_rto_spec`: a deadline `later(at, rto)` is the spec's `at + rto` as
stored (`min · far`), since `min (at + min rto far) far = min (at + rto)
far`. This is the getter for the timer rows (`timers_spec`: the
retransmission, persist and ECN deadlines read `now + rtt.rto`).

It is not the exact probe interval: `TcpSpec.finalize` copies the
unclipped `rtt.rto` into `probeInterval`, which `TcbRel.probeInterval`
relates exactly, and with a granularity above `2^63` (or a first sample
near the clock's horizon and no ceiling) the RTO passes `FAR` (Astra 19:07
must-fix 6, 21:07 item 9). That field needs the exact interval.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

/-- RFC 6298 sections 2.2 to 2.5: the scheduling RTO is the spec's, capped
at `far`. -/
theorem rto_spec {tc : control.Tcb} {t : TcpSpec.Tcb} (r : TcbRel tc t) :
    ∃ x, tc.rto = ok x ∧ x.val = min t.rtt.rto far := by
  have hr := r.rtt.rto
  obtain ⟨f, hf, hfv⟩ := TableProofs.ok_of_spec far_spec
  have hget : fictionet_core.rtt.Tcp.impl.rto tc.rtt = ok tc.rtt.rto := rfl
  have f63 : far = 2 ^ 63 := rfl
  have lim : RttSpec.clockLimit = 2 ^ 64 := rfl
  rw [lim] at hr
  have hcast : (UScalar.cast .U128 f).val = f.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  unfold control.Tcb.rto
  rw [hget, hf]
  simp only [bind_ok, lift]
  by_cases h : tc.rtt.rto > UScalar.cast .U128 f
  · have h' : f.val < tc.rtt.rto.val := by
      have : (UScalar.cast .U128 f).val < tc.rtt.rto.val := h
      omega
    simp only [h, ↓reduceIte]
    exact ⟨f, rfl, by omega⟩
  · have h' : tc.rtt.rto.val ≤ f.val := by
      have : ¬ (UScalar.cast .U128 f).val < tc.rtt.rto.val := h
      omega
    simp only [h, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.cast_val_eq]
    rw [Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)]
    omega

/-- A deadline `rto` after `at`, as `later` stores it, is the spec's
`at + rtt.rto` as stored. -/
theorem later_rto_spec {tc : control.Tcb} {t : TcpSpec.Tcb} (r : TcbRel tc t) (at' : U64) :
    ∃ x d, tc.rto = ok x ∧ control.later at' x = ok d ∧
      d.val = min (at'.val + t.rtt.rto) far := by
  obtain ⟨x, hx, hxv⟩ := rto_spec r
  obtain ⟨d, hd, hdv⟩ := later_spec at' x
  refine ⟨x, d, hx, hd, ?_⟩
  rw [hdv, hxv]
  have f63 : far = 2 ^ 63 := rfl
  omega

#print axioms rto_spec
#print axioms later_rto_spec

end TcpEngineRefines
