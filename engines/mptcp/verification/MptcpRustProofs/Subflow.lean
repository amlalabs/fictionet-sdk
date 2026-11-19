module

public import FictionetEngineMptcp.Groups.subflow_project
public import FictionetEngineMptcp.Groups.subflow_progress
import all Aeneas.Std.Scalar.SaturatingOps

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_engine_mptcp fictionet_proto_tcp

namespace MptcpRustProofs.Subflow

private theorem saturating128 (a b : U128) :
    (core.num.U128.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.U128.saturating_sub, UScalar.saturating_sub, Nat.zero_max,
    UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by scalar_tac)

private theorem saturating64 (a b : U64) :
    (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, Nat.zero_max,
    UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by scalar_tac)

/-- TCP's relative lift, written over the mathematical integers. -/
def relativeWords (origin base : Int) (wire : Nat) : Nat :=
  let d := ((wire : Int) - base) % 4294967296
  (base + (if d < 2147483648 then d else d - 4294967296) - origin).toNat

/-- The relative lift is total, including at the machine bounds. -/
theorem relative_words (origin base : U64) (wire : U32) :
    subflow.relative origin base wire ⦃ out =>
      out.val = relativeWords origin.val base.val wire.val ∧ out.val < 2 ^ 65 ⦄ := by
  unfold subflow.relative
  simp only [lift, bind_ok, subflow.CYCLE, subflow.HALF_CYCLE]
  step as ⟨residue, hRes⟩
  step as ⟨augmented, hAug⟩
  step as ⟨forward, hForward⟩
  step as ⟨delta, hDelta⟩
  step as ⟨candidate, hCandidate⟩
  have hResidue : residue.val = base.val % 4294967296 := by scalar_tac
  have hDeltaNat : delta.val = (wire.val + 4294967296 - residue.val) % 4294967296 := by
    scalar_tac
  have hCandidateNat : candidate.val = base.val + delta.val := by scalar_tac
  have hDeltaInt : (delta.val : Int) = ((wire.val : Int) - base.val) % 4294967296 := by
    omega
  have hDeltaBound : delta.val < 4294967296 := by
    rw [hDeltaNat]
    exact Nat.mod_lt _ (by decide)
  have hCandidateBound : candidate.val < 2 ^ 65 := by scalar_tac
  unfold relativeWords
  rw [← hDeltaInt]
  split
  · rename_i h
    have low : (delta.val : Int) < 2147483648 := by scalar_tac
    simp only [low, ↓reduceIte, WP.spec_ok, saturating128]
    constructor <;> scalar_tac
  · rename_i h
    have high : ¬ (delta.val : Int) < 2147483648 := by scalar_tac
    simp only [high, ↓reduceIte]
    step as ⟨lowerOrigin, hLower⟩
    simp only [saturating128]
    constructor <;> scalar_tac

private theorem clamp_scale (scale : U8) :
    (if scale < 14#u8 then ok scale else ok 14#u8) =
      ok (if scale < 14#u8 then scale else 14#u8 : U8) := by
  split <;> rfl

/-- A SYN advertises the literal window. Later windows use the peer's
negotiated shift, limited to 14 as in TCP's offered-window rule. -/
theorem offered_window_spec (syn : Bool) (window : U16) (scale : U8) :
    subflow.offered_window syn window scale ⦃ out =>
      out.val = window.val * 2 ^ (if syn then 0 else min 14 scale.val) ⦄ := by
  unfold subflow.offered_window
  cases syn
  · simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok, clamp_scale]
    let shift : U8 := if scale < 14#u8 then scale else 14#u8
    have shiftVal : shift.val = min 14 scale.val := by
      unfold shift
      split <;> scalar_tac
    have hShift : shift.val < 32 := by rw [shiftVal]; omega
    change (UScalar.cast .U32 window <<< shift) ⦃ out =>
      out.val = window.val * 2 ^ min 14 scale.val ⦄
    step as ⟨out, hOut⟩
    rw [Nat.shiftLeft_eq, shiftVal] at hOut
    have hProduct : window.val * 2 ^ min 14 scale.val < 2 ^ 32 := calc
      _ ≤ 65535 * 2 ^ 14 := by
        exact Nat.mul_le_mul (by scalar_tac) (Nat.pow_le_pow_right (by decide) (by omega))
      _ < _ := by decide
    scalar_tac
  · simp only [↓reduceIte, Nat.pow_zero, Nat.mul_one, WP.spec_ok]
    scalar_tac

private theorem base_result (frame : subflow.Frame) (syn : Bool) :
    (if syn then ok frame.irs else ok frame.receive_next) =
      ok (if syn then frame.irs else frame.receive_next) := by
  cases syn <;> rfl

def synSet (header : tcp.Header) : Bool := (header.flags &&& tcp.flags.SYN) != 0#u8

def urgentOffset (header : tcp.Header) : Option Nat :=
  if (header.flags &&& tcp.flags.URG) != 0#u8 then some header.urgent_pointer.val else none

/-- The translated coordinate projection returns normally for every header
and frame, even when a wire position lifts outside the unsigned TCP frame. -/
theorem project_words (frame : subflow.Frame) (header : tcp.Header) :
    let base := if synSet header then frame.irs else frame.receive_next
    let seq := relativeWords frame.irs.val base.val header.sequence.val
    subflow.project frame header ⦃ out =>
      out.seq.val = seq ∧
      out.sub_ack.val = relativeWords frame.iss.val frame.send_next.val header.acknowledgment.val ∧
      out.window.val = header.window.val * 2 ^ (if synSet header then 0 else min 14 frame.send_scale.val) ∧
      out.urgent.map (·.val) = (urgentOffset header).map (seq + ·) ⦄ := by
  unfold subflow.project synSet urgentOffset
  simp only [lift, bind_ok]
  simp only [base_result, bind_ok]
  step with relative_words as ⟨seq, hSeqVal, hSeqBound⟩
  step with relative_words as ⟨ack, hAckVal, _⟩
  step with offered_window_spec as ⟨window, hWindow⟩
  split
  · step as ⟨urgent, hPosition⟩
    refine ⟨hSeqVal, hAckVal, hWindow, ?_⟩
    simp only [Option.map_some, Option.some.injEq]
    scalar_tac
  · simp only [WP.spec_ok, Option.map_none, and_true]
    exact ⟨hSeqVal, hAckVal, hWindow⟩

theorem progress_words (irs : U64) (counters : subflow.Counters) :
    subflow.progress irs counters ⦃ out =>
      out.acknowledged.val = counters.send_una.val - counters.iss.val ∧
      out.receive_next.val = counters.receive_next.val - irs.val ∧
      out.send_window.val = counters.send_window.val ⦄ := by
  simp [subflow.progress, lift, bind_ok, saturating64]

end MptcpRustProofs.Subflow
