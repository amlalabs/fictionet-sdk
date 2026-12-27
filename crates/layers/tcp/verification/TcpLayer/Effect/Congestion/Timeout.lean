import FictionetLayerTcp
import Library

/-! # `congestion::timeout`, the one place proofs read it

`timeout` handles a Reno retransmission timeout (RFC 5681 section 3.1 equations
4 and 5, RFC 6582 section 3.2 step 4): sets `cwnd` to `mss`, clears
`duplicate_acks`, sets `recovery` to `Timeout` and `recover` to `next - 1`, and
recomputes `ssthresh` via `loss_threshold` unless SND.UNA was already
retransmitted by the timer.

`timeout_effect` states a run as `TimeoutRun`. It is the only proof that
unfolds `congestion.timeout`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- What a run of `congestion::timeout` answered. -/
inductive TimeoutRun (c : congestion.Congestion) (flight next : U64) (una_resent_by_timer : Bool) :
    congestion.Congestion → Prop
  /-- SND.UNA was already retransmitted by the timer: `ssthresh` is kept. -/
  | alreadyResent {rec : U64}
      (resent : una_resent_by_timer = true)
      (recoverCall : seq.sub0 next 1#u64 = ok rec) :
      TimeoutRun c flight next una_resent_by_timer
        { c with
          cwnd := c.mss,
          duplicate_acks := 0#u64,
          recovery := .Timeout,
          recover := rec }
  /-- First timeout for this SND.UNA: `ssthresh` is set from `loss_threshold`. -/
  | fresh {threshold rec : U64}
      (notResent : una_resent_by_timer = false)
      (thresholdCall : congestion.loss_threshold flight c.mss = ok threshold)
      (recoverCall : seq.sub0 next 1#u64 = ok rec) :
      TimeoutRun c flight next una_resent_by_timer
        { c with
          cwnd := c.mss,
          ssthresh := threshold,
          duplicate_acks := 0#u64,
          recovery := .Timeout,
          recover := rec }

/-- The effect lemma of `congestion::timeout`, the only proof that unfolds it. -/
theorem timeout_effect (c : congestion.Congestion) (flight next : U64) (una_resent_by_timer : Bool)
    (out : congestion.Congestion) :
    congestion.timeout c flight next una_resent_by_timer = ok out ↔
      TimeoutRun c flight next una_resent_by_timer out := by
  unfold congestion.timeout
  constructor
  · intro h
    cases una_resent_by_timer with
    | true =>
      simp only [↓reduceIte, bind_ok] at h
      obtain ⟨rec, hsub, hok⟩ := Library.bind_ok_inv h
      cases Library.ok_inj hok
      exact .alreadyResent rfl hsub
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pair, hpair, h1⟩ := Library.bind_ok_inv h
      obtain ⟨th, hth, hpairOk⟩ := Library.bind_ok_inv hpair
      have hp := Library.ok_inj hpairOk
      subst hp
      obtain ⟨rec, hsub, hok⟩ := Library.bind_ok_inv h1
      cases Library.ok_inj hok
      exact .fresh rfl hth hsub
  · intro run
    cases run with
    | alreadyResent resent recoverCall =>
      simp only [resent, ↓reduceIte, Library.bind_ok_pair]
      rw [recoverCall, bind_ok]
    | fresh notResent thresholdCall recoverCall =>
      simp only [notResent, Bool.false_eq_true, ↓reduceIte]
      rw [thresholdCall, bind_ok, Library.bind_ok_pair, recoverCall, bind_ok]

end TcpEffect.Congestion
