import TcpLayer.Lemmas.Row.Path.SizeRefusal.LimitSegment
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.SetPath
import TcpLayer.Effect.Congestion.LoweredAfterSyn
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec

/-! # The runs of `Conn::limit_segment` for a size refusal

`limit_segment_ok`: `limit_segment` with `Limit::Segment cap` always answers
(native `crates/layers/tcp/src/icmp.rs`: it only compares and lowers values).

`limit_segment_kept`: when the send MSS and the SMSS with the options every
segment carries fit `cap - 20`, the run lowers neither: it writes the path
MSS `min path_mss (cap - 20)` alone (`setPath`), and leaves `owes` as it was.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSizeRefusal

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `lower_send_mss` answers when the options fit the raw MSS. -/
theorem lower_send_mss_ok (self : conn.Conn B E) (raw options : U64)
    (fits : options.val ≤ raw.val) :
    ∃ after, icmp.Conn.lower_send_mss iR iM eR eM self raw options = ok after := by
  obtain ⟨mss, hmss, _⟩ := Library.ok_of_spec (UScalar.sub_spec (x := raw) (y := options)
    (by scalar_tac))
  have pathMss : (if raw < self.incarnation.send_cold.path_mss then ok raw
      else ok self.incarnation.send_cold.path_mss : Result U64) =
      ok (if raw < self.incarnation.send_cold.path_mss then raw
        else self.incarnation.send_cold.path_mss) := by
    split <;> rfl
  have sendMss : (if mss < self.incarnation.agreed.send_mss then ok (mss, true)
      else ok (self.incarnation.agreed.send_mss, self.owes) : Result (U64 × Bool)) =
      ok (if mss < self.incarnation.agreed.send_mss then mss else self.incarnation.agreed.send_mss,
        if mss < self.incarnation.agreed.send_mss then true else self.owes) := by
    split <;> rfl
  unfold icmp.Conn.lower_send_mss
  rw [pathMss, bind_ok, hmss, bind_ok, sendMss, bind_ok]
  simp only [uncurry_apply_pair]
  by_cases below : mss < self.incarnation.congestion.mss
  · rw [ite_eq_left below]
    have positive : self.incarnation.congestion.mss.val ≠ 0 := by
      have : mss.val < self.incarnation.congestion.mss.val := below
      omega
    obtain ⟨_, before, -, -⟩ :=
      TcpLayerCongestion.lowered_before_data_spec self.incarnation.congestion mss
    cases self.incarnation.state <;> simp only [bind_ok, uncurry_apply_pair] <;>
    · split
      · rw [before, bind_ok]; exact ⟨_, rfl⟩
      · simp only [lift, bind_ok]
        split
        · rw [TcpEffect.lowered_after_syn_eq _ mss positive, bind_ok]; exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
  · rw [ite_eq_right below]
    exact ⟨_, rfl⟩

/-- `limit_segment` with `Limit::Segment cap` always answers. -/
theorem limit_segment_ok (self : conn.Conn B E) (cap : U32) (total header : U16) :
    ∃ after, icmp.Conn.limit_segment iR iM eR eM self (.Segment cap) total header = ok after := by
  obtain ⟨raw, rawVal, eq⟩ := limit_segment_eq iR iM eR eM self cap total header
  rw [eq]
  split
  · exact ⟨_, rfl⟩
  · have options := segmentOptions_val self
    exact lower_send_mss_ok iR iM eR eM self raw _ (by split at options <;> omega)

/-- `lower_send_mss` that lowers neither the send MSS nor the SMSS writes the
path MSS alone. -/
theorem lower_send_mss_kept (self : conn.Conn B E) (raw options : U64)
    (fits : options.val ≤ raw.val)
    (sendFits : self.incarnation.agreed.send_mss.val ≤ raw.val - options.val)
    (congFits : self.incarnation.congestion.mss.val ≤ raw.val - options.val) :
    icmp.Conn.lower_send_mss iR iM eR eM self raw options =
      ok (TcpLayerSentFrame.setPath (if raw < self.incarnation.send_cold.path_mss then raw
        else self.incarnation.send_cold.path_mss) self) := by
  obtain ⟨mss, hmss, hmssv⟩ := Library.ok_of_spec (UScalar.sub_spec (x := raw) (y := options)
    (by scalar_tac))
  have mssRead : mss.val = raw.val - options.val := by scalar_tac
  have pathMss : (if raw < self.incarnation.send_cold.path_mss then ok raw
      else ok self.incarnation.send_cold.path_mss : Result U64) =
      ok (if raw < self.incarnation.send_cold.path_mss then raw
        else self.incarnation.send_cold.path_mss) := by
    split <;> rfl
  have notSend : ¬ mss < self.incarnation.agreed.send_mss := by
    intro lt
    have : mss.val < self.incarnation.agreed.send_mss.val := lt
    omega
  have notCong : ¬ mss < self.incarnation.congestion.mss := by
    intro lt
    have : mss.val < self.incarnation.congestion.mss.val := lt
    omega
  unfold icmp.Conn.lower_send_mss
  rw [pathMss, bind_ok, hmss, bind_ok, ite_eq_right notSend, bind_ok]
  simp only [uncurry_apply_pair]
  rw [ite_eq_right notCong]

/-- A size refusal whose limit fits the send MSS and the SMSS with the options
writes the path MSS alone, cut to `cap - 20`. -/
theorem limit_segment_kept (self : conn.Conn B E) (cap : U32) (total header : U16)
    (atLeast : 28 ≤ cap.val - 20)
    (sendFits : self.incarnation.agreed.send_mss.val + (segmentOptions self).val ≤ cap.val - 20)
    (congFits : self.incarnation.congestion.mss.val + (segmentOptions self).val ≤ cap.val - 20) :
    ∃ pm : U64, pm.val = min self.incarnation.send_cold.path_mss.val (cap.val - 20) ∧
      icmp.Conn.limit_segment iR iM eR eM self (.Segment cap) total header =
        ok (TcpLayerSentFrame.setPath pm self) := by
  obtain ⟨raw, rawVal, eq⟩ := limit_segment_eq iR iM eR eM self cap total header
  have options := segmentOptions_val self
  rw [eq, ite_eq_right (by omega), lower_send_mss_kept iR iM eR eM self raw _
    (by split at options <;> omega) (by omega) (by omega)]
  exact ⟨_, by split <;> scalar_tac, rfl⟩

end TcpLayerSizeRefusal
