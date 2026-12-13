import TcpLayer.Lemmas.Row.Path.SizeRefusal.PathBound
import TcpLayer.Effect.Congestion.LoweredAfterSyn
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec

/-! # The row's path facts after a size refusal

`RowPathCong.of_segment_limit`: after `limit_segment` with
`Limit::Segment cap` (`SegmentLimitRun`), the row's path facts hold against
an incarnation whose path limit is the old one cut by `cap` when `cap`
lowers it (at least the TCP header and `MIN_SEND_MSS`, below the old
limit: the `.pathMtuReduced t cap` a `pathLimited` event logs), and the old
one otherwise (a plain `unsentSeg … (.tooLarge cap)` logs no path event).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowPath

set_option autoImplicit false

namespace TcpLayerSizeRefusal

/-- The SMSS a `PathWindow` leaves: the old one cut by `mss`. -/
theorem PathWindow.mss_val {B E : Type} {self : conn.Conn B E} {mss : U64} {c : congestion.Congestion}
    (w : TcpEffect.PathWindow self mss c) :
    c.mss.val = min self.incarnation.congestion.mss.val mss.val := by
  cases w with
  | kept notBelow =>
    exact (Nat.min_eq_left (Nat.le_of_not_gt fun h => notBelow ((UScalar.lt_equiv _ _).mpr h))).symm
  | beforeData below before lowered =>
    obtain ⟨cw, run, _, _⟩ := TcpLayerCongestion.lowered_before_data_spec self.incarnation.congestion mss
    obtain rfl := Result.ok_injective (lowered.symm.trans run)
    exact (Nat.min_eq_right (Nat.le_of_lt ((UScalar.lt_equiv _ _).mp below))).symm
  | afterSyn below after synAcked lowered =>
    have positive : self.incarnation.congestion.mss.val ≠ 0 := by
      have : mss.val < self.incarnation.congestion.mss.val := (UScalar.lt_equiv _ _).mp below
      omega
    obtain rfl := Result.ok_injective (lowered.symm.trans (TcpEffect.lowered_after_syn_eq _ mss positive))
    exact (Nat.min_eq_right (Nat.le_of_lt ((UScalar.lt_equiv _ _).mp below))).symm
  | afterData below after dataAcked =>
    exact (Nat.min_eq_right (Nat.le_of_lt ((UScalar.lt_equiv _ _).mp below))).symm

/-- The path MSS of the native write: the old one cut by the raw MSS. -/
theorem pathWritten_path_mss_val {B E : Type} (self : conn.Conn B E) (rawMss mss : U64)
    (c : congestion.Congestion) :
    (TcpEffect.pathWritten self rawMss mss c).send_cold.path_mss.val =
      min self.send_cold.path_mss.val rawMss.val := by
  unfold TcpEffect.pathWritten
  change (if rawMss < self.incarnation.send_cold.path_mss then rawMss
    else self.incarnation.send_cold.path_mss).val = _
  split_ifs with h
  · exact (Nat.min_eq_right (Nat.le_of_lt ((UScalar.lt_equiv _ _).mp h))).symm
  · exact (Nat.min_eq_left (Nat.le_of_not_gt fun h' => h ((UScalar.lt_equiv _ _).mpr h'))).symm

/-- The row's path facts after a size refusal `cap`, against an incarnation
whose path limit is the old one cut by `cap` exactly when `cap` lowers it. -/
theorem RowPathCong.of_segment_limit {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RowPathCong row inc) {cap : U32} (run : SegmentLimitRun row cap row')
    (pl : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      cfgPath rb key (rowIpVersion row) inc'.proto =
        if fixedHeaderLen + minSendMss ≤ cap.val ∧ cap.val < cfgPath rb key (rowIpVersion row) inc.proto
        then cap.val else cfgPath rb key (rowIpVersion row) inc.proto) :
    RowPathCong row' inc' := by
  cases run with
  | small below =>
    refine ⟨fun four live rb key => ?_, h.mss_path, h.path_floor⟩
    rw [pl rb key, ite_eq_right (by unfold fixedHeaderLen minSendMss; omega)]
    exact h.path_sync four live rb key
  | written atLeast rawMssVal mssVal window =>
    rename_i rawMss mss c
    have same : (TcpEffect.pathWritten row rawMss mss c).state = row.state ∧
        (TcpEffect.pathWritten row rawMss mss c).ends = row.ends ∧
        (TcpEffect.pathWritten row rawMss mss c).agreed.stamps = row.agreed.stamps ∧
        (TcpEffect.pathWritten row rawMss mss c).congestion = c := ⟨rfl, rfl, rfl, rfl⟩
    have hv : rowIpVersion (TcpEffect.pathWritten row rawMss mss c) = rowIpVersion row := by
      unfold rowIpVersion; rw [same.2.1]
    have ho : rowOptions (TcpEffect.pathWritten row rawMss mss c) = rowOptions row := by
      unfold rowOptions; rw [same.2.2.1]
    have hpm := pathWritten_path_mss_val row rawMss mss c
    have hcm : c.mss.val = min row.congestion.mss.val mss.val := PathWindow.mss_val window
    have optVal : (segmentOptions row).val = rowOptions row := by
      rw [segmentOptions_val]; unfold rowOptions; cases row.agreed.stamps <;> rfl
    refine ⟨fun four live rb key => ?_, fun four live far => ?_, fun four live => ?_⟩
    · rw [same.1] at four live
      rw [hv, pl rb key, path_sync_after_written h four live rb key cap.val atLeast rawMssVal]
      unfold fixedHeaderLen minSendMss
      split_ifs with c1 c2 c2 <;> first | rfl | omega
    · rw [same.1] at four live
      rw [same.2.2.2, hcm, ho, hpm, rawMssVal]
      rw [mssVal, rawMssVal, optVal] at *
      have hrow : row.send_cold.path_mss ≠ seq.FAR →
          row.congestion.mss.val + rowOptions row ≤ row.send_cold.path_mss.val :=
        h.mss_path four live
      have ho12 : rowOptions row ≤ 12 := by unfold rowOptions; split <;> omega
      by_cases far0 : row.send_cold.path_mss = seq.FAR
      · have : row.send_cold.path_mss.val = 2 ^ 64 - 1 := by rw [far0, seq.FAR_val]; rfl
        have capLt : cap.val < 2 ^ 32 := cap.hBounds
        simp only [Nat.min_def]; split_ifs <;> omega
      · have := hrow far0
        simp only [Nat.min_def]; split_ifs <;> omega
    · rw [same.1] at four live
      rw [hpm, rawMssVal]
      have := h.path_floor four live
      simp only [Nat.min_def]; split_ifs <;> omega

/-- The path limit after a `.pathMtuReduced t cap` that lowers it is `cap`. -/
theorem cfgPath_after_reduced {M : Type} (rb : Usize) (key : Std.Array U8 32#usize) (v : IpVersion)
    (tr : List (Entry M)) (t cap : Nat)
    (lowers : cap < cfgPath rb key v (proj tr)) :
    cfgPath rb key v (proj (tr ++ [.wire (.pathMtuReduced t cap)])) = cap := by
  unfold cfgPath at lowers ⊢
  have := pathLimit_proj_append_reduced ((tcpLocalConfigOf rb key).pathVersion v) tr [] [] t cap
    (fun _ h => by cases h) (fun _ h => by cases h)
  simp only [List.nil_append] at this
  rw [this]
  exact Nat.min_eq_right (Nat.le_of_lt lowers)

/-- `RowPathCong.of_segment_limit` against the log that records the cut,
when `cap` lowers the path limit. -/
theorem RowPathCong.of_segment_limit_reduced {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RowPathCong row inc) {cap : U32} (run : SegmentLimitRun row cap row') (t : Nat)
    (proto : inc'.proto = proj (entries inc.log ++ [.wire (.pathMtuReduced t cap.val)]))
    (incProto : inc.proto = proj (entries inc.log))
    (lowers : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      fixedHeaderLen + minSendMss ≤ cap.val ∧ cap.val < cfgPath rb key (rowIpVersion row) inc.proto) :
    RowPathCong row' inc' := by
  refine RowPathCong.of_segment_limit h run fun rb key => ?_
  rw [ite_eq_left (lowers rb key), proto]
  have l := (lowers rb key).2
  rw [incProto] at l
  exact cfgPath_after_reduced rb key _ _ t cap.val l

/-- `RowPathCong.of_segment_limit` against an unchanged log, when `cap`
does not lower the path limit. -/
theorem RowPathCong.of_segment_limit_kept {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RowPathCong row inc) {cap : U32} (run : SegmentLimitRun row cap row')
    (proto : inc'.proto = inc.proto)
    (kept : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      ¬ (fixedHeaderLen + minSendMss ≤ cap.val ∧ cap.val < cfgPath rb key (rowIpVersion row) inc.proto)) :
    RowPathCong row' inc' :=
  RowPathCong.of_segment_limit h run fun rb key => by rw [ite_eq_right (kept rb key), proto]

end TcpLayerSizeRefusal
