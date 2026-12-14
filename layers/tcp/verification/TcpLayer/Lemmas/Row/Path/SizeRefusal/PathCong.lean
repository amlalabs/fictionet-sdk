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

variable {deviceMtu : Aeneas.Std.U32}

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

/-- The send MSS of the native write: the old one cut by `mss`. -/
theorem pathWritten_send_mss_val {B E : Type} (self : conn.Conn B E) (rawMss mss : U64)
    (c : congestion.Congestion) :
    (TcpEffect.pathWritten self rawMss mss c).agreed.send_mss.val =
      min self.agreed.send_mss.val mss.val := by
  unfold TcpEffect.pathWritten
  change (if mss < self.incarnation.agreed.send_mss then mss
    else self.incarnation.agreed.send_mss).val = _
  split_ifs with h
  · exact (Nat.min_eq_right (Nat.le_of_lt ((UScalar.lt_equiv _ _).mp h))).symm
  · exact (Nat.min_eq_left (Nat.le_of_not_gt fun h' => h ((UScalar.lt_equiv _ _).mpr h'))).symm

/-- The row's path facts after a size refusal `cap`, against an incarnation
whose path limit is the old one cut by `cap` exactly when `cap` lowers it. -/
theorem RowPathCong.of_segment_limit {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RowPathCong deviceMtu row inc) {cap : U32} (run : SegmentLimitRun row cap row')
    (pl : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      cfgPath deviceMtu rb key (rowIpVersion row) inc'.proto =
        if fixedHeaderLen + minSendMss ≤ cap.val ∧ cap.val < cfgPath deviceMtu rb key (rowIpVersion row) inc.proto
        then cap.val else cfgPath deviceMtu rb key (rowIpVersion row) inc.proto) :
    RowPathCong deviceMtu row' inc' := by
  cases run with
  | small below =>
    exact h.of_cfgPath fun rb key => by
      rw [pl rb key, ite_eq_right (by unfold fixedHeaderLen minSendMss; omega)]
  | written atLeast rawMssVal mssVal window =>
    rename_i rawMss mss c
    have optVal : (segmentOptions row).val = rowOptions row := by
      rw [segmentOptions_val]; unfold rowOptions; cases row.agreed.stamps <;> rfl
    have capLt : cap.val < 2 ^ 32 := cap.hBounds
    exact h.of_cut (cap.val - 20) (by omega) (RowPathCong.same_state rfl) rfl rfl
      (by rw [pathWritten_path_mss_val, rawMssVal])
      (by
        show c.mss.val = _
        rw [PathWindow.mss_val window, mssVal, rawMssVal, optVal])
      (by rw [pathWritten_send_mss_val, mssVal, rawMssVal, optVal])
      (fun four => by
        have := h.path_floor four
        rw [pathWritten_path_mss_val, rawMssVal]
        simp only [Nat.min_def]; split_ifs <;> omega)
      (fun rb key => by
        rw [pl rb key]
        unfold fixedHeaderLen minSendMss at *
        simp only [Nat.min_def]
        split_ifs <;> omega)

/-- The path limit after a `.pathMtuReduced t cap` that lowers it is `cap`. -/
theorem cfgPath_after_reduced {M : Type} (rb : Usize) (key : Std.Array U8 32#usize) (v : IpVersion)
    (tr : List (Entry M)) (t cap : Nat)
    (lowers : cap < cfgPath deviceMtu rb key v (proj tr)) :
    cfgPath deviceMtu rb key v (proj (tr ++ [.wire (.pathMtuReduced t cap)])) = cap := by
  unfold cfgPath at lowers ⊢
  have := pathLimit_proj_append_reduced ((tcpLocalConfigOf rb deviceMtu key).pathVersion v) tr [] [] t cap
    (fun _ h => by cases h) (fun _ h => by cases h)
  simp only [List.nil_append] at this
  rw [this]
  exact Nat.min_eq_right (Nat.le_of_lt lowers)

/-- `RowPathCong.of_segment_limit` against the log that records the cut,
when `cap` lowers the path limit. -/
theorem RowPathCong.of_segment_limit_reduced {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RowPathCong deviceMtu row inc) {cap : U32} (run : SegmentLimitRun row cap row') (t : Nat)
    (proto : inc'.proto = proj (entries inc.log ++ [.wire (.pathMtuReduced t cap.val)]))
    (incProto : inc.proto = proj (entries inc.log))
    (lowers : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      fixedHeaderLen + minSendMss ≤ cap.val ∧ cap.val < cfgPath deviceMtu rb key (rowIpVersion row) inc.proto) :
    RowPathCong deviceMtu row' inc' := by
  refine RowPathCong.of_segment_limit h run fun rb key => ?_
  rw [ite_eq_left (lowers rb key), proto]
  have l := (lowers rb key).2
  rw [incProto] at l
  exact cfgPath_after_reduced rb key _ _ t cap.val l

/-- `RowPathCong.of_segment_limit` against an unchanged log, when `cap`
does not lower the path limit. -/
theorem RowPathCong.of_segment_limit_kept {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RowPathCong deviceMtu row inc) {cap : U32} (run : SegmentLimitRun row cap row')
    (proto : inc'.proto = inc.proto)
    (kept : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      ¬ (fixedHeaderLen + minSendMss ≤ cap.val ∧ cap.val < cfgPath deviceMtu rb key (rowIpVersion row) inc.proto)) :
    RowPathCong deviceMtu row' inc' :=
  RowPathCong.of_segment_limit h run fun rb key => by rw [ite_eq_right (kept rb key), proto]

end TcpLayerSizeRefusal
