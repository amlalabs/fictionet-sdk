import FictionetLayerTcp
import Library
import TcpLayer.Effect.Congestion.Constants

/-! # `congestion::open_ack`, the one place proofs read it

`open_ack` handles a new acknowledgment outside fast recovery (RFC 5681
section 3.1). It clears `duplicate_acks` and sets `recovery` to `None`, then:
- on zero acknowledged bytes, leaves `cwnd` and `round_end` unchanged;
- in slow start (`cwnd < ssthresh`), grows `cwnd` by `min(bytes, mss)` capped
  at `LARGEST_WINDOW`;
- in congestion avoidance while `una < round_end`, waits without growing `cwnd`;
- in congestion avoidance once `round_end ≤ una`, grows `cwnd` by
  `min(bytes, mss)` capped at `LARGEST_WINDOW` and sets `round_end := next`.

`open_ack_effect` states a run as `OpenAckRun`. It is the only proof that
unfolds `congestion.open_ack`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- What a run of `congestion::open_ack` answered. -/
inductive OpenAckRun (c : congestion.Congestion) (bytes una next : U64) :
    congestion.Congestion → Prop
  /-- Zero acknowledged bytes: clears duplicate ACKs and recovery only. -/
  | zero (isZero : bytes = 0#u64) :
      OpenAckRun c bytes una next
        { c with duplicate_acks := 0#u64, recovery := .None }
  /-- Slow start (`cwnd < ssthresh`): grows `cwnd` by `min(bytes, mss)` capped at `LARGEST_WINDOW`. -/
  | slowStart {inc cwnd' : U64}
      (nonZero : bytes ≠ 0#u64)
      (slow : c.cwnd.val < c.ssthresh.val)
      (step : seq.min64 bytes c.mss = ok inc)
      (capped : seq.min64 (core.num.U64.saturating_add c.cwnd inc) 1073725440#u64 = ok cwnd') :
      OpenAckRun c bytes una next
        { c with cwnd := cwnd', duplicate_acks := 0#u64, recovery := .None }
  /-- Congestion avoidance within the same round (`una < round_end`): waits without growing `cwnd`. -/
  | avoidWait
      (nonZero : bytes ≠ 0#u64)
      (avoid : c.ssthresh.val ≤ c.cwnd.val)
      (wait : una.val < c.round_end.val) :
      OpenAckRun c bytes una next
        { c with duplicate_acks := 0#u64, recovery := .None }
  /-- Congestion avoidance at or past `round_end`: grows `cwnd` once and advances `round_end := next`. -/
  | avoidGrow {inc cwnd' : U64}
      (nonZero : bytes ≠ 0#u64)
      (avoid : c.ssthresh.val ≤ c.cwnd.val)
      (ready : c.round_end.val ≤ una.val)
      (step : seq.min64 bytes c.mss = ok inc)
      (capped : seq.min64 (core.num.U64.saturating_add c.cwnd inc) 1073725440#u64 = ok cwnd') :
      OpenAckRun c bytes una next
        { c with cwnd := cwnd', duplicate_acks := 0#u64, recovery := .None, round_end := next }

/-- The effect lemma of `congestion::open_ack`, the only proof that unfolds it. -/
theorem open_ack_effect (c : congestion.Congestion) (bytes una next : U64)
    (out : congestion.Congestion) :
    congestion.open_ack c bytes una next = ok out ↔ OpenAckRun c bytes una next out := by
  unfold congestion.open_ack
  constructor
  · intro h
    by_cases hz : bytes = 0#u64
    · simp only [hz, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .zero hz
    · simp only [hz, ↓reduceIte] at h
      by_cases hslow : c.cwnd.val < c.ssthresh.val
      · have hslow' : c.cwnd < c.ssthresh := hslow
        simp only [hslow', ↓reduceIte] at h
        obtain ⟨inc, hstep, h1⟩ := Library.bind_ok_inv h
        simp only [lift, bind_ok] at h1
        rw [congestion.LARGEST_WINDOW_eq, bind_ok] at h1
        obtain ⟨cwnd', hcap, hok⟩ := Library.bind_ok_inv h1
        cases Library.ok_inj hok
        exact .slowStart hz hslow hstep hcap
      · have hslow' : ¬ (c.cwnd < c.ssthresh) := hslow
        simp only [hslow', ↓reduceIte] at h
        by_cases hwait : una.val < c.round_end.val
        · have hwait' : una < c.round_end := hwait
          simp only [hwait', ↓reduceIte] at h
          cases Library.ok_inj h
          exact .avoidWait hz (by omega) hwait
        · have hwait' : ¬ (una < c.round_end) := hwait
          simp only [hwait', ↓reduceIte] at h
          obtain ⟨inc, hstep, h1⟩ := Library.bind_ok_inv h
          simp only [lift, bind_ok] at h1
          rw [congestion.LARGEST_WINDOW_eq, bind_ok] at h1
          obtain ⟨cwnd', hcap, hok⟩ := Library.bind_ok_inv h1
          cases Library.ok_inj hok
          exact .avoidGrow hz (by omega) (by omega) hstep hcap
  · intro run
    cases run with
    | zero isZero =>
      simp only [isZero, ↓reduceIte]
    | slowStart nonZero slow step capped =>
      have hslow' : c.cwnd < c.ssthresh := slow
      simp only [nonZero, hslow', ↓reduceIte]
      rw [step, bind_ok]
      simp only [lift, bind_ok]
      rw [congestion.LARGEST_WINDOW_eq, bind_ok, capped, bind_ok]
    | avoidWait nonZero avoid wait =>
      have hslow' : ¬ (c.cwnd < c.ssthresh) := by show ¬ (c.cwnd.val < c.ssthresh.val); omega
      have hwait' : una < c.round_end := wait
      simp only [nonZero, hslow', hwait', ↓reduceIte]
    | avoidGrow nonZero avoid ready step capped =>
      have hslow' : ¬ (c.cwnd < c.ssthresh) := by show ¬ (c.cwnd.val < c.ssthresh.val); omega
      have hwait' : ¬ (una < c.round_end) := by show ¬ (una.val < c.round_end.val); omega
      simp only [nonZero, hslow', hwait', ↓reduceIte]
      rw [step, bind_ok]
      simp only [lift, bind_ok]
      rw [congestion.LARGEST_WINDOW_eq, bind_ok, capped, bind_ok]

end TcpEffect.Congestion
