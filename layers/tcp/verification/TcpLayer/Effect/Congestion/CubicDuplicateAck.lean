import FictionetLayerTcp
import Library
import TcpLayer.Effect.Congestion.Constants

/-! # `congestion::cubic_duplicate_ack`, the one place proofs read it

`cubic_duplicate_ack` handles a duplicate acknowledgment for CUBIC (RFC 9438
sections 4.2 and 4.6, RFC 6582 section 3.2 step 2):
- in fast recovery, increments `duplicate_acks` (saturating) and inflates
  `cwnd` by `mss` capped at `LARGEST_WINDOW`, answering `Resend.No`;
- outside fast recovery on the third duplicate ACK when `una` covers more than
  `recover`, runs `cubic_on_loss`, enters fast recovery with
  `cwnd := min(ssthresh + 3 * mss, LARGEST_WINDOW)` and `recover := next - 1`,
  answering `Resend.First`;
- outside fast recovery on the third duplicate ACK when `una` does not cover
  `recover`, increments `duplicate_acks` and answers `Resend.No`;
- otherwise increments `duplicate_acks` and answers `Resend.No`.

`cubic_duplicate_ack_effect` states a run as `CubicDuplicateAckRun`. It is the
only proof that unfolds `congestion.cubic_duplicate_ack`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- The incremented duplicate-ACK counter (saturating at `U64.max`). -/
def cubicNextDupCount (c : congestion.Congestion) : U64 :=
  core.num.U64.saturating_add c.duplicate_acks 1#u64

/-- What a run of `congestion::cubic_duplicate_ack` answered. -/
inductive CubicDuplicateAckRun (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight una next : U64) :
    congestion.Congestion × congestion.Cubic × conn.Resend → Prop
  /-- Already in fast recovery: inflates `cwnd` by `mss` capped at `LARGEST_WINDOW`. -/
  | inFast {cwnd' : U64}
      (inRecovery : c.recovery = .Fast)
      (capped : seq.min64 (core.num.U64.saturating_add c.cwnd c.mss) 1073725440#u64 = ok cwnd') :
      CubicDuplicateAckRun c cb flight una next
        ({ c with cwnd := cwnd', duplicate_acks := cubicNextDupCount c }, cb, .No)
  /-- Third duplicate ACK covering `recover`: runs `cubic_on_loss` and enters fast recovery. -/
  | enterFast {reduced : congestion.Congestion} {cb_out : congestion.Cubic}
      {threeMss cwnd' rec : U64}
      (notFast : c.recovery ≠ .Fast)
      (third : cubicNextDupCount c = 3#u64)
      (covered : congestion.covers una c.recover = ok true)
      (loss : congestion.cubic_on_loss { c with duplicate_acks := 3#u64 } cb flight =
        ok (reduced, cb_out))
      (threeVal : threeMss.val = 3 * c.mss.val)
      (capped : seq.min64 (core.num.U64.saturating_add reduced.ssthresh threeMss)
        1073725440#u64 = ok cwnd')
      (recoverCall : seq.sub0 next 1#u64 = ok rec) :
      CubicDuplicateAckRun c cb flight una next
        ({ reduced with cwnd := cwnd', recovery := .Fast, recover := rec }, cb_out, .First)
  /-- Third duplicate ACK not covering `recover`: stays out of fast recovery. -/
  | thirdUncovered
      (notFast : c.recovery ≠ .Fast)
      (third : cubicNextDupCount c = 3#u64)
      (uncovered : congestion.covers una c.recover = ok false) :
      CubicDuplicateAckRun c cb flight una next
        ({ c with duplicate_acks := 3#u64 }, cb, .No)
  /-- Duplicate ACK count is not 3 outside fast recovery: counts only. -/
  | countOnly
      (notFast : c.recovery ≠ .Fast)
      (notThird : cubicNextDupCount c ≠ 3#u64) :
      CubicDuplicateAckRun c cb flight una next
        ({ c with duplicate_acks := cubicNextDupCount c }, cb, .No)

/-- The effect lemma of `congestion::cubic_duplicate_ack`, the only proof that unfolds it. -/
theorem cubic_duplicate_ack_effect (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight una next : U64)
    (out : congestion.Congestion × congestion.Cubic × conn.Resend) :
    congestion.cubic_duplicate_ack c cb flight una next = ok out ↔
      CubicDuplicateAckRun c cb flight una next out := by
  unfold congestion.cubic_duplicate_ack
  constructor
  · intro h
    simp only [lift, bind_ok] at h
    cases hrec : c.recovery with
    | Fast =>
      simp only [hrec, bind_ok, ↓reduceIte] at h
      rw [congestion.LARGEST_WINDOW_eq, bind_ok] at h
      obtain ⟨cwnd', hcap, hok⟩ := Library.bind_ok_inv h
      cases Library.ok_inj hok
      have run := CubicDuplicateAckRun.inFast (cb := cb) (flight := flight) (una := una) (next := next) hrec hcap
      rwa [hrec] at run
    | None | Timeout =>
      have hnf : c.recovery ≠ .Fast := by rw [hrec]; nofun
      simp only [hrec, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : cubicNextDupCount c = 3#u64
      · have h3' : core.num.U64.saturating_add c.duplicate_acks 1#u64 = 3#u64 := h3
        simp only [h3', ↓reduceIte] at h
        obtain ⟨cov, hcov, hrest⟩ := Library.bind_ok_inv h
        cases cov with
        | true =>
          simp only [↓reduceIte] at hrest
          obtain ⟨reduced, cb_out, hloss, h1⟩ := Library.bind_pair_ok_inv hrest
          obtain ⟨three, hthree, h2⟩ := Library.bind_ok_inv h1
          rw [congestion.LARGEST_WINDOW_eq, bind_ok] at h2
          obtain ⟨cwnd', hcap, h4⟩ := Library.bind_ok_inv h2
          obtain ⟨rec, hsub, hok⟩ := Library.bind_ok_inv h4
          cases Library.ok_inj hok
          exact .enterFast hnf h3 hcov (by rw [hrec]; exact hloss)
            ((Library.mul_iff 3#u64 c.mss three).mp hthree) hcap hsub
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hrest
          cases Library.ok_inj hrest
          have run := CubicDuplicateAckRun.thirdUncovered (cb := cb) (flight := flight) (una := una) (next := next) hnf h3 hcov
          rwa [hrec] at run
      · have h3' : core.num.U64.saturating_add c.duplicate_acks 1#u64 ≠ 3#u64 := h3
        simp only [h3', ↓reduceIte] at h
        cases Library.ok_inj h
        have run := CubicDuplicateAckRun.countOnly (cb := cb) (flight := flight) (una := una) (next := next) hnf h3
        rwa [hrec] at run
  · intro run
    simp only [lift, bind_ok]
    cases run with
    | inFast inRecovery capped =>
      simp only [inRecovery, bind_ok, ↓reduceIte]
      rw [congestion.LARGEST_WINDOW_eq, bind_ok, capped, bind_ok]
      rfl
    | enterFast notFast third covered loss threeVal capped recoverCall =>
      have h3' : core.num.U64.saturating_add c.duplicate_acks 1#u64 = 3#u64 := third
      cases hrec : c.recovery with
      | Fast => exact absurd hrec notFast
      | None | Timeout =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, h3']
        rw [covered, bind_ok]
        simp only [↓reduceIte]
        rw [hrec] at loss
        simp [loss, (Library.mul_iff 3#u64 c.mss _).mpr threeVal, congestion.LARGEST_WINDOW_eq, capped,
          recoverCall]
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
