import FictionetLayerTcp
import Library

/-! # `congestion::idle_restart`, the one place proofs read it

`idle_restart` enforces RFC 5681 section 4.1: when `idle_ms > rto_ms`, `cwnd`
is reduced to `min(initial_window(c.mss), c.cwnd)`; otherwise the congestion
state is unchanged.

`idle_restart_effect` states a run as `IdleRestartRun`. It is the only proof
that unfolds `congestion.idle_restart`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- What a run of `congestion::idle_restart` answered. -/
inductive IdleRestartRun (c : congestion.Congestion) (idle_ms rto_ms : U64) :
    congestion.Congestion → Prop
  /-- Idle past one RTO: `cwnd` is clamped to `min(initial_window c.mss, c.cwnd)`. -/
  | restarted {iw cwnd' : U64}
      (idle : rto_ms.val < idle_ms.val)
      (iwCall : congestion.initial_window c.mss = ok iw)
      (clamped : seq.min64 iw c.cwnd = ok cwnd') :
      IdleRestartRun c idle_ms rto_ms { c with cwnd := cwnd' }
  /-- Not idle past one RTO: congestion state is unchanged. -/
  | kept (active : idle_ms.val ≤ rto_ms.val) :
      IdleRestartRun c idle_ms rto_ms c

/-- The effect lemma of `congestion::idle_restart`, the only proof that unfolds it. -/
theorem idle_restart_effect (c : congestion.Congestion) (idle_ms rto_ms : U64)
    (out : congestion.Congestion) :
    congestion.idle_restart c idle_ms rto_ms = ok out ↔
      IdleRestartRun c idle_ms rto_ms out := by
  unfold congestion.idle_restart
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
