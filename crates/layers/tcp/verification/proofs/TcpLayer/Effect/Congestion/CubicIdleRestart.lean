import FictionetLayerTcp
import Library

/-! # `congestion::cubic_idle_restart`, the one place proofs read it

`cubic_idle_restart` enforces RFC 9438 sections 4.2 and 5.8: when
`idle_ms > rto_ms`, `cwnd` drops to `min(initial_window(c.mss), c.cwnd)` and
`epoch_active`, `cwnd_cnt` and `est_rem` clear; otherwise both states are kept.

`cubic_idle_restart_effect` states a run as `CubicIdleRestartRun`. It is the
only proof that unfolds `congestion.cubic_idle_restart`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- What a run of `congestion::cubic_idle_restart` answered. -/
inductive CubicIdleRestartRun (c : congestion.Congestion) (cb : congestion.Cubic)
    (idle_ms rto_ms : U64) : congestion.Congestion × congestion.Cubic → Prop
  /-- Idle past one RTO: clamps `cwnd` and resets the active CUBIC epoch. -/
  | restarted {iw cwnd' : U64}
      (idle : rto_ms.val < idle_ms.val)
      (iwCall : congestion.initial_window c.mss = ok iw)
      (clamped : seq.min64 iw c.cwnd = ok cwnd') :
      CubicIdleRestartRun c cb idle_ms rto_ms
        ({ c with cwnd := cwnd' },
         { cb with epoch_active := false, cwnd_cnt := 0#u64, est_rem := 0#u64 })
  /-- Not idle past one RTO: both states are unchanged. -/
  | kept (active : idle_ms.val ≤ rto_ms.val) :
      CubicIdleRestartRun c cb idle_ms rto_ms (c, cb)

/-- The effect lemma of `congestion::cubic_idle_restart`, the only proof that unfolds it. -/
theorem cubic_idle_restart_effect (c : congestion.Congestion) (cb : congestion.Cubic)
    (idle_ms rto_ms : U64) (out : congestion.Congestion × congestion.Cubic) :
    congestion.cubic_idle_restart c cb idle_ms rto_ms = ok out ↔
      CubicIdleRestartRun c cb idle_ms rto_ms out := by
  unfold congestion.cubic_idle_restart
  constructor
  · intro h
    by_cases hidle : rto_ms.val < idle_ms.val
    · have hidle' : idle_ms > rto_ms := hidle
      simp only [hidle', ↓reduceIte] at h
      obtain ⟨iw, hiw, h1⟩ := Library.bind_ok_inv h
      obtain ⟨cwnd', hmin, hok⟩ := Library.bind_ok_inv h1
      cases Library.ok_inj hok
      exact .restarted hidle hiw hmin
    · have hidle' : ¬ (idle_ms > rto_ms) := hidle
      simp only [hidle', ↓reduceIte] at h
      cases Library.ok_inj h
      exact .kept (by omega)
  · intro run
    cases run with
    | restarted idle iwCall clamped =>
      have hidle' : idle_ms > rto_ms := idle
      simp only [hidle', ↓reduceIte]
      rw [iwCall, bind_ok, clamped, bind_ok]
    | kept active =>
      have hidle' : ¬ (idle_ms > rto_ms) := by show ¬ (rto_ms.val < idle_ms.val); omega
      simp only [hidle', ↓reduceIte]

end TcpEffect.Congestion
