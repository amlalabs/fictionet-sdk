import FictionetLayerTcp
import Library

/-! # `congestion::new_ack`, the one place proofs read it

`new_ack` dispatches a new acknowledgment to `recovery_ack` while in fast
recovery (`c.recovery = .Fast`), and to `open_ack` otherwise.

`new_ack_effect` states a run as `NewAckRun`; `new_ack_fast_eq` and
`new_ack_open_eq` state the whole-`Result` equations for the two branches.
These are the only proofs that unfold `congestion.new_ack`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- What a run of `congestion::new_ack` answered. -/
inductive NewAckRun (c : congestion.Congestion) (bytes una ack next : U64) :
    congestion.Congestion → Prop
  /-- In fast recovery: dispatched to `recovery_ack`. -/
  | fast {out : congestion.Congestion}
      (inRecovery : c.recovery = .Fast)
      (call : congestion.recovery_ack c bytes ack = ok out) :
      NewAckRun c bytes una ack next out
  /-- Outside fast recovery: dispatched to `open_ack`. -/
  | openAck {out : congestion.Congestion}
      (notFast : c.recovery ≠ .Fast)
      (call : congestion.open_ack c bytes una next = ok out) :
      NewAckRun c bytes una ack next out

/-- In fast recovery, `new_ack` is `recovery_ack`, failures included. -/
theorem new_ack_fast_eq (c : congestion.Congestion) (bytes una ack next : U64)
    (h : c.recovery = .Fast) :
    congestion.new_ack c bytes una ack next = congestion.recovery_ack c bytes ack := by
  unfold congestion.new_ack
  cases c with
  | mk cwnd ssthresh mss duplicate_acks recovery round_end recover repair hystart =>
    dsimp only at h
    subst h
    simp only [Library.bind_ok_pair, ↓reduceIte]

/-- Outside fast recovery, `new_ack` is `open_ack`, failures included. -/
theorem new_ack_open_eq (c : congestion.Congestion) (bytes una ack next : U64)
    (h : c.recovery ≠ .Fast) :
    congestion.new_ack c bytes una ack next = congestion.open_ack c bytes una next := by
  unfold congestion.new_ack
  cases c with
  | mk cwnd ssthresh mss duplicate_acks recovery round_end recover repair hystart =>
    dsimp only at h
    cases recovery with
    | None => simp only [Library.bind_ok_pair, Bool.false_eq_true, ↓reduceIte]
    | Fast => exact absurd rfl h
    | Timeout => simp only [Library.bind_ok_pair, Bool.false_eq_true, ↓reduceIte]

/-- The effect lemma of `congestion::new_ack`. -/
theorem new_ack_effect (c : congestion.Congestion) (bytes una ack next : U64)
    (out : congestion.Congestion) :
    congestion.new_ack c bytes una ack next = ok out ↔
      NewAckRun c bytes una ack next out := by
  constructor
  · intro h
    by_cases hfast : c.recovery = .Fast
    · rw [new_ack_fast_eq c bytes una ack next hfast] at h
      exact .fast hfast h
    · rw [new_ack_open_eq c bytes una ack next hfast] at h
      exact .openAck hfast h
  · intro run
    cases run with
    | fast inRecovery call =>
      rw [new_ack_fast_eq c bytes una ack next inRecovery]
      exact call
    | openAck notFast call =>
      rw [new_ack_open_eq c bytes una ack next notFast]
      exact call

end TcpEffect.Congestion
