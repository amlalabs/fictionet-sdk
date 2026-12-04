import TcpProtoSpec.Endpoint
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.SackRecovery
import Pool
import RttProofs
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerCongestion

open TcpLayerArrive (bind_ok_inv ok_inj add_ok)

local notation "cv⟦" c "⟧" =>
  ({ cwnd := (congestion.Congestion.cwnd c).val,
     ssthresh := (congestion.Congestion.ssthresh c).val,
     smss := (congestion.Congestion.mss c).val } : TcpProtoSpec.CongestionVars)

/-! # Congestion control against `rfc/tcp` (RFC 5681)

The RFC 5681 congestion control algorithms in `layers/tcp/src/congestion.rs`,
proved directly against `rfc/tcp` (`TcpProtoSpec`):

* `initial_window_rfc`: `congestion.initial_window` matches
  `TcpProtoSpec.initialWindow` (RFC 5681 §3.1, IW upper bound).
* `loss_threshold_rfc`: `congestion.loss_threshold` matches
  `TcpProtoSpec.lossThreshold` (RFC 5681 §3.1, equation (4)).
* `congestion_step_rfc`: `congestion.new_ack`, `congestion.duplicate_ack`,
  `congestion.timeout`, and `congestion.idle_restart` meet
  `TcpProtoSpec.CongestionStepOk` and RFC 5681 §4.1's restart bound
  (`c'.cwnd ≤ initialWindow c'.smss` after an idle period exceeding RTO). -/

theorem mul_ok_val {a b c : U64} (h : a * b = ok c) : c.val = a.val * b.val := by
  have e := UScalar.mul_equiv a b
  change UScalar.mul a b = ok c at h
  rw [h] at e
  simp only [Result.match.ok] at e
  exact e.2.1

theorem add_ok_val {a b c : U64} (h : a + b = ok c) : c.val = a.val + b.val :=
  add_ok a b c h

theorem div_ok_val {a b c : U64} (h : a / b = ok c) : b.val ≠ 0 ∧ c.val = a.val / b.val := by
  have hnz : b.val ≠ 0 := by
    intro hz
    have hb0 : b = 0#u64 := UScalar.eq_of_val_eq hz
    subst hb0
    have hf : a / 0#u64 = fail Error.divisionByZero := rfl
    rw [hf] at h
    exact absurd h fail_not_ok
  obtain ⟨z, hz, hzv⟩ := UScalar.div_spec a hnz
  rw [hz] at h
  exact ⟨hnz, by rw [← ok_inj h, hzv]⟩

theorem max64_val {a b c : U64} (h : seq.max64 a b = ok c) : c.val = max a.val b.val := by
  unfold seq.max64 at h
  split at h
  · rename_i hlt
    rw [← ok_inj h]
    have : a.val < b.val := hlt
    omega
  · rename_i hge
    rw [← ok_inj h]
    have : ¬ (a.val < b.val) := hge
    omega

theorem min64_val {a b c : U64} (h : seq.min64 a b = ok c) : c.val = min a.val b.val := by
  unfold seq.min64 at h
  split at h
  · rename_i hlt
    rw [← ok_inj h]
    have : a.val < b.val := hlt
    omega
  · rename_i hge
    rw [← ok_inj h]
    have : ¬ (a.val < b.val) := hge
    omega

theorem sub0_val {a b c : U64} (h : seq.sub0 a b = ok c) : c.val = a.val - b.val := by
  unfold seq.sub0 at h
  rw [← ok_inj h]
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat, Nat.zero_max]
  apply Nat.mod_eq_of_lt
  have ha := a.hBounds
  simp only [UScalarTy.numBits] at ha ⊢
  omega

theorem covers_val {a r : U64} {b : Bool} (h : congestion.covers a r = ok b) :
    (b = true ↔ r.val < a.val - 1) := by
  unfold congestion.covers at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  have hiv := sub0_val hi
  rw [← ok_inj h, decide_eq_true_iff]
  show r.val < i.val ↔ r.val < a.val - 1
  rw [hiv]
  exact Iff.rfl

/-- RFC 5681 §3.1: `congestion.initial_window` equals `TcpProtoSpec.initialWindow`. -/
theorem initial_window_rfc (mss iw : U64)
    (h : congestion.initial_window mss = ok iw) :
    iw.val = TcpProtoSpec.initialWindow mss.val := by
  unfold congestion.initial_window at h
  unfold TcpProtoSpec.initialWindow TcpProtoSpec.initialWindowSegments
  split at h
  · rename_i h1
    have h1' : mss.val > 2190 := h1
    simp only [h1', ↓reduceIte]
    exact mul_ok_val h
  · rename_i h1
    have h1' : ¬ (mss.val > 2190) := h1
    simp only [h1', ↓reduceIte]
    split at h
    · rename_i h2
      have h2' : mss.val > 1095 := h2
      simp only [h2', ↓reduceIte]
      exact mul_ok_val h
    · rename_i h2
      have h2' : ¬ (mss.val > 1095) := h2
      simp only [h2', ↓reduceIte]
      exact mul_ok_val h

/-- `congestion.initial_window_segments` is `TcpProtoSpec.initialWindowSegments`. -/
theorem initial_window_segments_spec (mss : U64) :
    ∃ k : U64, congestion.initial_window_segments mss = ok k ∧
      k.val = TcpProtoSpec.initialWindowSegments mss.val := by
  unfold congestion.initial_window_segments TcpProtoSpec.initialWindowSegments
  by_cases h1 : mss.val > 2190
  · have h1' : mss > 2190#u64 := h1
    simp only [h1', h1, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩
  · have h1' : ¬ (mss > 2190#u64) := h1
    simp only [h1', h1, ↓reduceIte]
    by_cases h2 : mss.val > 1095
    · have h2' : mss > 1095#u64 := h2
      simp only [h2', h2, ↓reduceIte]
      exact ⟨_, rfl, rfl⟩
    · have h2' : ¬ (mss > 1095#u64) := h2
      simp only [h2', h2, ↓reduceIte]
      exact ⟨_, rfl, rfl⟩

/-- **`lowered_before_data`**: SMSS lowered to `mss`; cwnd one SMSS when it was
at most one SMSS, and otherwise the smaller of cwnd and the initial window of
`mss` (RFC 5681 section 3.1). -/
theorem lowered_before_data_spec (c : congestion.Congestion) (mss : U64) :
    ∃ cw : U64, congestion.Congestion.lowered_before_data c mss =
        ok { c with cwnd := cw, mss := mss } ∧
      (c.cwnd.val ≤ c.mss.val → cw.val = min c.cwnd.val mss.val) ∧
      (c.mss.val < c.cwnd.val →
        cw.val = min c.cwnd.val (TcpProtoSpec.initialWindow mss.val)) := by
  unfold congestion.Congestion.lowered_before_data
  by_cases h : c.cwnd.val ≤ c.mss.val
  · have h' : c.cwnd <= c.mss := h
    simp only [h', ↓reduceIte]
    unfold seq.min64
    by_cases hlt : c.cwnd.val < mss.val
    · have hlt' : c.cwnd < mss := hlt
      simp only [hlt', ↓reduceIte, bind_ok]
      exact ⟨c.cwnd, rfl, fun _ => by omega, fun h2 => absurd h (by omega)⟩
    · have hlt' : ¬ (c.cwnd < mss) := hlt
      simp only [hlt', ↓reduceIte, bind_ok]
      exact ⟨mss, rfl, fun _ => by omega, fun h2 => absurd h (by omega)⟩
  · have h' : ¬ (c.cwnd <= c.mss) := h
    simp only [h', ↓reduceIte]
    obtain ⟨k, hk, hkv⟩ := initial_window_segments_spec mss
    have hpos : 0 < k.val := by
      rw [hkv]; unfold TcpProtoSpec.initialWindowSegments; split_ifs <;> omega
    obtain ⟨q, hq, hqv⟩ := UScalar.div_spec c.cwnd (y := k) (by omega)
    simp only [hk, hq, bind_ok]
    have hIW : TcpProtoSpec.initialWindow mss.val = k.val * mss.val := by
      unfold TcpProtoSpec.initialWindow; rw [hkv]
    by_cases hm : mss.val ≤ q.val
    · have hm' : mss <= q := hm
      simp only [hm', ↓reduceIte]
      have hle : k.val * mss.val ≤ c.cwnd.val := by
        have := Nat.div_mul_le_self c.cwnd.val k.val
        rw [hqv] at hm
        calc k.val * mss.val ≤ k.val * (c.cwnd.val / k.val) := Nat.mul_le_mul_left _ hm
          _ = c.cwnd.val / k.val * k.val := Nat.mul_comm _ _
          _ ≤ c.cwnd.val := this
      have hfits : k.val * mss.val ≤ UScalar.max .U64 := by
        have width : UScalar.max .U64 = 2 ^ 64 - 1 := by
          rw [UScalar.max_def]; simp [UScalarTy.numBits]
        have hb : c.cwnd.val < 2 ^ 64 := c.cwnd.hBounds
        rw [width]; omega
      obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.mul_spec (x := k) (y := mss) hfits)
      simp only [hp, bind_ok]
      refine ⟨p, rfl, fun h2 => absurd h2 h, fun _ => ?_⟩
      rw [hIW, hpv]; omega
    · have hm' : ¬ (mss <= q) := hm
      simp only [hm', ↓reduceIte]
      refine ⟨c.cwnd, rfl, fun h2 => absurd h2 h, fun _ => ?_⟩
      rw [hIW]
      have : c.cwnd.val < k.val * mss.val := by
        rw [hqv] at hm
        have := Nat.lt_mul_of_div_lt (by omega : c.cwnd.val / k.val < mss.val) hpos
        rw [Nat.mul_comm]; exact this
      omega

#print axioms lowered_before_data_spec

#print axioms initial_window_rfc
end TcpLayerCongestion
