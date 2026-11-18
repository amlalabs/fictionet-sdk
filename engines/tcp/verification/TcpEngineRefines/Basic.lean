import FictionetEngineTcp
import TcpEngineSpec
import Queue

/-! # The translated TCP engine against TcpEngineSpec: arithmetic

Theorems about the Aeneas translation of `engines/tcp/src`, one per
translated function, for every input that meets the stated bounds. Each
names the spec function it computes. The bounds are where a machine
integer meets the spec's natural numbers; each is stated, not assumed
away, and `TcpEngineRefines.Examples` shows them met by concrete runs.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-! ## Conversions: the engine's values as the spec's -/

/-- RFC 5681 congestion state, octets as natural numbers. -/
def cong (c : control.Congestion) : TcpSpec.Congestion :=
  { cwnd := c.cwnd.val, ssthresh := c.ssthresh.val, mss := c.mss.val, initial := c.initial.val,
    duplicateAcks := c.duplicate_acks.val, fastRecovery := c.fast_recovery,
    timeoutRecovery := c.timeout_recovery, limitedSent := c.limited_sent.val,
    limitedAllowance := c.limited_allowance.val, bytesAcked := c.bytes_acked.val }

/-- The engine's fixed choices, as the spec's `Choice`. The engine never
resets on illegal options, sets no retransmission deadline of its own,
never clears the estimator, never reuses TIME-WAIT and sends no
keep-alive octet. -/
def choice (c : control.Choice) : TcpSpec.Choice :=
  { ackDelay := c.ack_delay.map (·.val), initialWindow := c.initial_window.map (·.val),
    lossThreshold := c.loss_threshold.map (·.val), oneSegment := c.one_segment.map (·.val),
    restartWindow := c.restart_window.map (·.val), growth := c.growth.map (·.val),
    slowStartAtThreshold := c.slow_start_at_threshold, closeOk := c.close_ok }

/-- A wire value as the spec's `UInt32`. -/
def seq (s : U32) : TcpSpec.Seq := UInt32.ofNat s.val

/-! ## Small helpers -/

theorem min64_spec (a b : U64) : control.min64 a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold control.min64
  split <;> simp only [spec_ok] <;> scalar_tac

theorem max64_spec (a b : U64) : control.max64 a b ⦃ r => r.val = max a.val b.val ⦄ := by
  unfold control.max64
  split <;> simp only [spec_ok] <;> scalar_tac

/-- Natural-number subtraction, as the spec's `Nat` `-` and `Int.toNat`. -/
theorem sub0_spec (a b : U64) : control.sub0 a b ⦃ r => r.val = a.val - b.val ⦄ := by
  unfold control.sub0
  split
  · simp only [spec_ok]; scalar_tac
  · obtain ⟨r, hr, hv, _⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := a) (y := b) (by scalar_tac))
    rw [hr]
    simpa only [spec_ok] using hv

attribute [step] min64_spec max64_spec sub0_spec

/-- RFC 5681 section 3.1 (`TcpSpec.pick`). -/
theorem pick_spec (c : Option U64) (low high : U64) :
    control.pick c low high ⦃ r => r.val = TcpSpec.pick (c.map (·.val)) low.val high.val ∧ r.val ≤ high.val ⦄ := by
  unfold control.pick
  cases c with
  | none => simp [TcpSpec.pick]
  | some x => step* ; simp_all [TcpSpec.pick]

attribute [step] pick_spec

/-- RFC 5681 section 3.1 (`TcpSpec.initialWindow`), for an MSS below `2^62`. -/
theorem initial_window_spec (mss : U64) (small : mss.val < 2 ^ 62) :
    control.initial_window mss ⦃ r => r.val = TcpSpec.initialWindow mss.val ⦄ := by
  unfold control.initial_window
  split
  · step* by scalar_tac
    simp only [TcpSpec.initialWindow]
    split <;> scalar_tac
  · split
    · step* by scalar_tac
      simp only [TcpSpec.initialWindow]
      split_ifs <;> scalar_tac
    · step* by scalar_tac
      simp only [TcpSpec.initialWindow]
      split_ifs <;> scalar_tac

/-- RFC 5681 section 3.1, equation (4) (`TcpSpec.lossThreshold`). -/
theorem loss_threshold_spec (flight mss : U64) (small : mss.val < 2 ^ 62) :
    control.loss_threshold flight mss ⦃ r => r.val = TcpSpec.lossThreshold flight.val mss.val ⦄ := by
  unfold control.loss_threshold
  step* by scalar_tac
  simp_all [TcpSpec.lossThreshold]

attribute [step] loss_threshold_spec

/-- RFC 5681 section 3.1 (`TcpSpec.chosenThreshold`). -/
theorem chosen_threshold_spec (c : control.Choice) (flight mss : U64) (small : mss.val < 2 ^ 62) :
    control.chosen_threshold c flight mss ⦃ r =>
      r.val = TcpSpec.chosenThreshold (choice c) flight.val mss.val ∧ r.val ≤ max (flight.val / 2) (2 * mss.val) ⦄ := by
  unfold control.chosen_threshold
  step* by scalar_tac
  simp_all [TcpSpec.chosenThreshold, choice, TcpSpec.lossThreshold]

attribute [step] chosen_threshold_spec

/-- RFC 5681 section 3.2 step 1 (`TcpSpec.limitedTransmit`). -/
theorem limited_transmit_spec (c : control.Congestion) :
    control.limited_transmit c ⦃ r => r.val = TcpSpec.limitedTransmit (cong c) ⦄ := by
  unfold control.limited_transmit
  cases h : c.fast_recovery <;> simp [TcpSpec.limitedTransmit, cong, h]

end TcpEngineRefines
