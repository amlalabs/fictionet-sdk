import FictionetLayerTcp
import Library
import TcpLayer.Effect.Congestion.Constants

/-! # `congestion::duplicate_ack`, the one place proofs read it

`duplicate_ack` handles a duplicate acknowledgment for Reno/NewReno (RFC 5681
section 3.2, RFC 6582 section 3.2 step 2):
- in fast recovery, increments `duplicate_acks` (saturating) and inflates
  `cwnd` by `mss` capped at `LARGEST_WINDOW`, answering `Resend.No`;
- outside fast recovery on the third duplicate ACK when `una` covers more than
  `recover`, enters fast recovery (`ssthresh := loss_threshold`,
  `cwnd := ssthresh + 3 * mss` saturating, `recover := next - 1`), answering
  `Resend.First`;
- outside fast recovery on the third duplicate ACK when `una` does not cover
  `recover`, increments `duplicate_acks` and answers `Resend.No`;
- otherwise increments `duplicate_acks` and answers `Resend.No`.

`duplicate_ack_effect` states a run as `DuplicateAckRun`. It is the only proof
that unfolds `congestion.duplicate_ack`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- The incremented duplicate-ACK counter (saturating at `U64.max`). -/
def nextDupCount (c : congestion.Congestion) : U64 :=
  core.num.U64.saturating_add c.duplicate_acks 1#u64

/-- What a run of `congestion::duplicate_ack` answered. -/
inductive DuplicateAckRun (c : congestion.Congestion) (flight una next : U64) :
    congestion.Congestion × conn.Resend → Prop
  /-- Already in fast recovery: inflates `cwnd` by `mss` capped at `LARGEST_WINDOW`. -/
  | inFast {cwnd' : U64}
      (inRecovery : c.recovery = .Fast)
      (capped : seq.min64 (core.num.U64.saturating_add c.cwnd c.mss) 1073725440#u64 = ok cwnd') :
      DuplicateAckRun c flight una next
        ({ c with cwnd := cwnd', duplicate_acks := nextDupCount c }, .No)
  /-- Third duplicate ACK covering `recover`: enters fast recovery and triggers fast retransmit. -/
  | enterFast {threshold threeMss rec : U64}
      (notFast : c.recovery ≠ .Fast)
      (third : nextDupCount c = 3#u64)
      (covered : congestion.covers una c.recover = ok true)
      (thresholdCall : congestion.loss_threshold flight c.mss = ok threshold)
      (threeVal : threeMss.val = 3 * c.mss.val)
      (recoverCall : seq.sub0 next 1#u64 = ok rec) :
      DuplicateAckRun c flight una next
        ({ c with
           cwnd := core.num.U64.saturating_add threshold threeMss,
           ssthresh := threshold,
           duplicate_acks := 3#u64,
           recovery := .Fast,
           recover := rec }, .First)
  /-- Third duplicate ACK not covering `recover`: stays out of fast recovery. -/
  | thirdUncovered
      (notFast : c.recovery ≠ .Fast)
      (third : nextDupCount c = 3#u64)
      (uncovered : congestion.covers una c.recover = ok false) :
      DuplicateAckRun c flight una next
        ({ c with duplicate_acks := 3#u64 }, .No)
  /-- Duplicate ACK count is not 3 outside fast recovery: counts only. -/
  | countOnly
      (notFast : c.recovery ≠ .Fast)
      (notThird : nextDupCount c ≠ 3#u64) :
      DuplicateAckRun c flight una next
        ({ c with duplicate_acks := nextDupCount c }, .No)

/-- The effect lemma of `congestion::duplicate_ack`, the only proof that unfolds it. -/
theorem duplicate_ack_effect (c : congestion.Congestion) (flight una next : U64)
    (out : congestion.Congestion × conn.Resend) :
    congestion.duplicate_ack c flight una next = ok out ↔
      DuplicateAckRun c flight una next out := by
  unfold congestion.duplicate_ack
  constructor
  · intro h
    simp only [lift, bind_ok] at h
    cases hrec : c.recovery with
    | Fast =>
      simp only [hrec, bind_ok, ↓reduceIte] at h
      rw [congestion.LARGEST_WINDOW_eq, bind_ok] at h
      obtain ⟨cwnd', hcap, hok⟩ := Library.bind_ok_inv h
      cases Library.ok_inj hok
      have run := DuplicateAckRun.inFast (flight := flight) (una := una) (next := next) hrec hcap
      rwa [hrec] at run
    | None =>
      simp only [hrec, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
      have hnf : c.recovery ≠ .Fast := by rw [hrec]; nofun
      by_cases h3 : nextDupCount c = 3#u64
      · have h3' : core.num.U64.saturating_add c.duplicate_acks 1#u64 = 3#u64 := h3
        simp only [h3', ↓reduceIte] at h
        obtain ⟨cov, hcov, hrest⟩ := Library.bind_ok_inv h
        cases cov with
        | true =>
          simp only [↓reduceIte] at hrest
          obtain ⟨th, hth, h1⟩ := Library.bind_ok_inv hrest
          obtain ⟨three, hthree, h2⟩ := Library.bind_ok_inv h1
          obtain ⟨rec, hsub, hok⟩ := Library.bind_ok_inv h2
          cases Library.ok_inj hok
          exact .enterFast hnf h3 hcov hth ((Library.mul_iff 3#u64 c.mss three).mp hthree) hsub
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hrest
          cases Library.ok_inj hrest
          have run := DuplicateAckRun.thirdUncovered (flight := flight) (una := una) (next := next) hnf h3 hcov
          rwa [hrec] at run
      · have h3' : core.num.U64.saturating_add c.duplicate_acks 1#u64 ≠ 3#u64 := h3
        simp only [h3', ↓reduceIte] at h
        cases Library.ok_inj h
        have run := DuplicateAckRun.countOnly (flight := flight) (una := una) (next := next) hnf h3
        rwa [hrec] at run
    | Timeout =>
      simp only [hrec, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
      have hnf : c.recovery ≠ .Fast := by rw [hrec]; nofun
      by_cases h3 : nextDupCount c = 3#u64
      · have h3' : core.num.U64.saturating_add c.duplicate_acks 1#u64 = 3#u64 := h3
        simp only [h3', ↓reduceIte] at h
        obtain ⟨cov, hcov, hrest⟩ := Library.bind_ok_inv h
        cases cov with
        | true =>
          simp only [↓reduceIte] at hrest
          obtain ⟨th, hth, h1⟩ := Library.bind_ok_inv hrest
          obtain ⟨three, hthree, h2⟩ := Library.bind_ok_inv h1
          obtain ⟨rec, hsub, hok⟩ := Library.bind_ok_inv h2
          cases Library.ok_inj hok
          exact .enterFast hnf h3 hcov hth ((Library.mul_iff 3#u64 c.mss three).mp hthree) hsub
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hrest
          cases Library.ok_inj hrest
          have run := DuplicateAckRun.thirdUncovered (flight := flight) (una := una) (next := next) hnf h3 hcov
          rwa [hrec] at run
      · have h3' : core.num.U64.saturating_add c.duplicate_acks 1#u64 ≠ 3#u64 := h3
        simp only [h3', ↓reduceIte] at h
        cases Library.ok_inj h
        have run := DuplicateAckRun.countOnly (flight := flight) (una := una) (next := next) hnf h3
        rwa [hrec] at run
  · intro run
    simp only [lift, bind_ok]
    cases run with
    | inFast inRecovery capped =>
      simp only [inRecovery, bind_ok, ↓reduceIte]
      rw [congestion.LARGEST_WINDOW_eq, bind_ok, capped, bind_ok]
      rfl
    | enterFast notFast third covered thresholdCall threeVal recoverCall =>
      have h3' : core.num.U64.saturating_add c.duplicate_acks 1#u64 = 3#u64 := third
      cases hrec : c.recovery with
      | Fast => exact absurd hrec notFast
      | None | Timeout =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, h3']
        rw [covered, bind_ok]
        simp only [↓reduceIte]
        rw [thresholdCall, bind_ok, (Library.mul_iff 3#u64 c.mss _).mpr threeVal, bind_ok]
        rw [recoverCall, bind_ok]
    | thirdUncovered notFast third uncovered =>
      have h3' : core.num.U64.saturating_add c.duplicate_acks 1#u64 = 3#u64 := third
      cases hrec : c.recovery with
      | Fast => exact absurd hrec notFast
      | None | Timeout =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, h3']
        rw [uncovered, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte]
    | countOnly notFast notThird =>
      have h3' : core.num.U64.saturating_add c.duplicate_acks 1#u64 ≠ 3#u64 := notThird
      cases hrec : c.recovery with
      | Fast => exact absurd hrec notFast
      | None | Timeout =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, h3']
        rfl

end TcpEffect.Congestion
