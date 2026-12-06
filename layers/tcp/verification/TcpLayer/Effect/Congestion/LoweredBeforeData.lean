import FictionetLayerTcp
import Library
import TcpLayer.Effect.Congestion.InitialWindowSegments

/-! # `Congestion::lowered_before_data`, the one place proofs read it

`lowered_before_data` updates `mss` before any data is sent:
- when `cwnd ≤ old mss` (e.g. one-SMSS initial window after a lost SYN), `cwnd`
  is capped at the new `mss`;
- otherwise, if `segments * mss ≤ cwnd` where `segments` is
  `initial_window_segments mss`, `cwnd` drops to `segments * mss`;
- otherwise `cwnd` stays as it was.

`lowered_before_data_effect` states a run as `LoweredBeforeDataRun`. It is the
only proof that unfolds `congestion.Congestion.lowered_before_data`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- What a run of `Congestion::lowered_before_data` answered. -/
inductive LoweredBeforeDataRun (self : congestion.Congestion) (mss : U64) :
    congestion.Congestion → Prop
  /-- `cwnd ≤ old mss`: `cwnd` is capped to `min(cwnd, mss)`. -/
  | atMostOneMss {cwnd' : U64}
      (le : self.cwnd.val ≤ self.mss.val)
      (cwnd : seq.min64 self.cwnd mss = ok cwnd') :
      LoweredBeforeDataRun self mss { self with cwnd := cwnd', mss := mss }
  /-- `cwnd > old mss` and `mss ≤ cwnd / segments`: `cwnd` drops to `segments * mss`. -/
  | clamped {segments cwnd' : U64}
      (gt : self.mss.val < self.cwnd.val)
      (segs : congestion.initial_window_segments mss = ok segments)
      (fits : mss.val ≤ self.cwnd.val / segments.val)
      (value : cwnd'.val = segments.val * mss.val) :
      LoweredBeforeDataRun self mss { self with cwnd := cwnd', mss := mss }
  /-- `cwnd > old mss` and `cwnd / segments < mss`: `cwnd` is kept. -/
  | kept {segments : U64}
      (gt : self.mss.val < self.cwnd.val)
      (segs : congestion.initial_window_segments mss = ok segments)
      (above : self.cwnd.val / segments.val < mss.val) :
      LoweredBeforeDataRun self mss { self with mss := mss }

/-- The effect lemma of `Congestion::lowered_before_data`, the only proof that unfolds it. -/
theorem lowered_before_data_effect (self : congestion.Congestion) (mss : U64)
    (out : congestion.Congestion) :
    congestion.Congestion.lowered_before_data self mss = ok out ↔
      LoweredBeforeDataRun self mss out := by
  unfold congestion.Congestion.lowered_before_data
  constructor
  · intro h
    by_cases hle : self.cwnd.val ≤ self.mss.val
    · have hle' : self.cwnd ≤ self.mss := hle
      simp only [hle', ↓reduceIte] at h
      obtain ⟨cwnd', hmin, hok⟩ := Library.bind_ok_inv h
      cases Library.ok_inj hok
      exact .atMostOneMss hle hmin
    · have hle' : ¬ (self.cwnd ≤ self.mss) := hle
      have hgt : self.mss.val < self.cwnd.val := by omega
      simp only [hle', ↓reduceIte] at h
      obtain ⟨segments, hsegs, hrest⟩ := Library.bind_ok_inv h
      have hsegEq : segments = initialWindowSegments mss :=
        (Library.ok_inj ((initial_window_segments_eq mss).symm.trans hsegs)).symm
      have hsegPos : segments.val ≠ 0 := by
        rw [hsegEq]
        have hseg := initialWindowSegments_bounds mss
        omega
      obtain ⟨q, hq, hqv⟩ := UScalar.div_spec self.cwnd (y := segments) hsegPos
      rw [hq, bind_ok] at hrest
      by_cases hfits : mss.val ≤ self.cwnd.val / segments.val
      · have hfits' : mss ≤ q := by show mss.val ≤ q.val; rw [hqv]; exact hfits
        simp only [hfits', ↓reduceIte] at hrest
        obtain ⟨cwnd', hmul, hok⟩ := Library.bind_ok_inv hrest
        cases Library.ok_inj hok
        exact .clamped hgt hsegs hfits ((Library.mul_iff segments mss cwnd').mp hmul)
      · have hfits' : ¬ (mss ≤ q) := by show ¬ (mss.val ≤ q.val); rw [hqv]; exact hfits
        simp only [hfits', ↓reduceIte] at hrest
        cases Library.ok_inj hrest
        exact .kept hgt hsegs (by omega)
  · intro run
    cases run with
    | atMostOneMss le cwnd =>
      have hle' : self.cwnd ≤ self.mss := le
      simp only [hle', ↓reduceIte]
      rw [cwnd, bind_ok]
    | clamped gt segs fits value =>
      rename_i segments cwnd'
      have hle' : ¬ (self.cwnd ≤ self.mss) := by show ¬ (self.cwnd.val ≤ self.mss.val); omega
      simp only [hle', ↓reduceIte]
      rw [segs, bind_ok]
      have hsegEq : segments = initialWindowSegments mss :=
        (Library.ok_inj ((initial_window_segments_eq mss).symm.trans segs)).symm
      have hsegPos : segments.val ≠ 0 := by
        rw [hsegEq]
        have hseg := initialWindowSegments_bounds mss
        omega
      obtain ⟨q, hq, hqv⟩ := UScalar.div_spec self.cwnd (y := segments) hsegPos
      rw [hq, bind_ok]
      have hfits' : mss ≤ q := by show mss.val ≤ q.val; rw [hqv]; exact fits
      simp only [hfits', ↓reduceIte]
      rw [(Library.mul_iff segments mss cwnd').mpr value, bind_ok]
    | kept gt segs above =>
      rename_i segments
      have hle' : ¬ (self.cwnd ≤ self.mss) := by show ¬ (self.cwnd.val ≤ self.mss.val); omega
      simp only [hle', ↓reduceIte]
      rw [segs, bind_ok]
      have hsegEq : segments = initialWindowSegments mss :=
        (Library.ok_inj ((initial_window_segments_eq mss).symm.trans segs)).symm
      have hsegPos : segments.val ≠ 0 := by
        rw [hsegEq]
        have hseg := initialWindowSegments_bounds mss
        omega
      obtain ⟨q, hq, hqv⟩ := UScalar.div_spec self.cwnd (y := segments) hsegPos
      rw [hq, bind_ok]
      have hfits' : ¬ (mss ≤ q) := by show ¬ (mss.val ≤ q.val); rw [hqv]; omega
      simp only [hfits', ↓reduceIte]

end TcpEffect.Congestion
