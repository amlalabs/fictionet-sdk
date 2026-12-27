import FictionetLayerTcp
import Library

/-! # `congestion::cubic_timeout`, the one place proofs read it

`cubic_timeout` handles a CUBIC retransmission timeout (RFC 9438 section 4.8,
RFC 6582 section 3.2 step 4): records `cwnd_prior := c.cwnd` unless already in
`Recovery.Timeout`, recomputes `ssthresh` via `cubic_ssthresh` unless SND.UNA
was already retransmitted by the timer, sets `cwnd := mss`, `duplicate_acks := 0`,
`recovery := Timeout`, `recover := next - 1`, and clears `w_max`, `k_ms`,
`epoch_active`, `cwnd_cnt` and `est_rem`.

`cubic_timeout_effect` states a run as `CubicTimeoutRun`. It is the only proof
that unfolds `congestion.cubic_timeout`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- `cwnd_prior` after a CUBIC timeout: kept if already in `Recovery.Timeout`, else `c.cwnd`. -/
def timeoutPrior (c : congestion.Congestion) (cb : congestion.Cubic) : U64 :=
  match c.recovery with
  | .Timeout => cb.cwnd_prior
  | _ => c.cwnd

/-- The CUBIC record after a CUBIC timeout. -/
def timeoutCubic (c : congestion.Congestion) (cb : congestion.Cubic) : congestion.Cubic :=
  { cb with
    cwnd_prior := timeoutPrior c cb,
    w_max := 0#u64,
    k_ms := 0#u64,
    epoch_active := false,
    cwnd_cnt := 0#u64,
    est_rem := 0#u64 }

/-- What a run of `congestion::cubic_timeout` answered. -/
inductive CubicTimeoutRun (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight next : U64) (una_resent_by_timer : Bool) :
    congestion.Congestion × congestion.Cubic → Prop
  /-- SND.UNA was already retransmitted by the timer: `ssthresh` is kept. -/
  | alreadyResent {rec : U64}
      (resent : una_resent_by_timer = true)
      (recoverCall : seq.sub0 next 1#u64 = ok rec) :
      CubicTimeoutRun c cb flight next una_resent_by_timer
        ({ c with
           cwnd := c.mss,
           duplicate_acks := 0#u64,
           recovery := .Timeout,
           recover := rec },
         timeoutCubic c cb)
  /-- First timeout for this SND.UNA: `ssthresh` is set from `cubic_ssthresh`. -/
  | fresh {threshold rec : U64}
      (notResent : una_resent_by_timer = false)
      (thresholdCall : congestion.cubic_ssthresh flight c.mss = ok threshold)
      (recoverCall : seq.sub0 next 1#u64 = ok rec) :
      CubicTimeoutRun c cb flight next una_resent_by_timer
        ({ c with
           cwnd := c.mss,
           ssthresh := threshold,
           duplicate_acks := 0#u64,
           recovery := .Timeout,
           recover := rec },
         timeoutCubic c cb)

/-- The effect lemma of `congestion::cubic_timeout`, the only proof that unfolds it. -/
theorem cubic_timeout_effect (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight next : U64) (una_resent_by_timer : Bool)
    (out : congestion.Congestion × congestion.Cubic) :
    congestion.cubic_timeout c cb flight next una_resent_by_timer = ok out ↔
      CubicTimeoutRun c cb flight next una_resent_by_timer out := by
  unfold congestion.cubic_timeout
  constructor
  · intro h
    obtain ⟨b, hb, h⟩ := Library.bind_ok_inv h
    obtain ⟨cbo, hcbo, h⟩ := Library.bind_ok_inv h
    obtain ⟨o, ho, h⟩ := Library.bind_ok_inv h
    obtain ⟨rec, hsub, h⟩ := Library.bind_ok_inv h
    cases Library.ok_inj h
    have hprior : cbo = { cb with cwnd_prior := timeoutPrior c cb } := by
      unfold timeoutPrior
      cases hr : c.recovery <;> rw [hr] at hb <;> cases Library.ok_inj hb <;>
        cases Library.ok_inj hcbo <;> rfl
    subst hprior
    cases hres : una_resent_by_timer
    · rw [hres] at ho
      obtain ⟨th, hth, ho⟩ := Library.bind_ok_inv ho
      cases Library.ok_inj ho
      exact .fresh rfl hth hsub
    · rw [hres] at ho
      cases Library.ok_inj ho
      exact .alreadyResent rfl hsub
  · intro run
    cases run with
    | alreadyResent resent recoverCall =>
      subst resent
      unfold timeoutCubic timeoutPrior
      cases c.recovery <;> simp [recoverCall]
    | fresh notResent thresholdCall recoverCall =>
      subst notResent
      unfold timeoutCubic timeoutPrior
      cases c.recovery <;> simp [thresholdCall, recoverCall]

end TcpEffect.Congestion
