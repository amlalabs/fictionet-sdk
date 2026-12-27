import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.SetPath

/-! # The row's path facts after a size refusal that lowers no path limit

A size refusal `cap` that keeps the send MSS writes the path MSS
`min path_mss (cap - 20)` alone (`limit_segment_kept`). When `cap` is at or
above the log's path limit it lowers no path limit (a plain `unsentSeg`), and
the row's path facts hold against the same log: the log's path limit is the
opening one cut by the learned path, and `cap - 20` is at or above it; the
send MSS and the SMSS (the send MSS, `RowPathCong.cong_eq`) with the options
fit `cap - 20`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowPath
open TcpLayerSentFrame (setPath)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerSizeRefusal

/-- The path facts of a row whose path MSS a size refusal `cap` cut, at or
above the log's path limit. -/
theorem setPath_pathCong_kept {Bf Rn : Type} {row r : conn.Conn Bf Rn} {inc inc2 : Inc Msg}
    {pm : U64} {cap : Nat}
    (atLeast : 48 ≤ cap - 20) (capLt : cap < 2 ^ 32)
    (pmVal : pm.val = min row.send_cold.path_mss.val (cap - 20))
    (sendFits : row.agreed.send_mss.val + rowOptions row ≤ cap - 20)
    (kept : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      cfgPath deviceMtu rb key (rowIpVersion row) inc.proto ≤ cap)
    (h : RowPathCong deviceMtu r inc2) (four : HasFourTuple r.state)
    (ends : r.ends = row.ends) (agreed : r.agreed = row.agreed)
    (pathEq : r.send_cold.path_mss = row.send_cold.path_mss)
    (pl : ∀ (rb : Usize) (key : Std.Array U8 32#usize) (v : IpVersion),
      cfgPath deviceMtu rb key v inc2.proto = cfgPath deviceMtu rb key v inc.proto) :
    RowPathCong deviceMtu (setPath pm r) inc2 := by
  have opts : rowOptions r = rowOptions row := by unfold rowOptions; rw [agreed]
  have ver : rowIpVersion r = rowIpVersion row := by unfold rowIpVersion; rw [ends]
  have smssEq : r.agreed.send_mss = row.agreed.send_mss := by rw [agreed]
  have cong : r.congestion.mss = r.agreed.send_mss := h.cong_eq four
  have smssFits : r.agreed.send_mss.val ≤ cap - 20 - rowOptions r := by
    rw [smssEq, opts]; omega
  have cmssFits : r.congestion.mss.val ≤ cap - 20 - rowOptions r := by
    rw [cong]; exact smssFits
  refine h.of_cut (cap - 20) (by omega) (RowPathCong.same_state rfl) rfl rfl ?_ ?_ ?_ ?_ ?_
  · show pm.val = min r.send_cold.path_mss.val (cap - 20)
    rw [pathEq]; exact pmVal
  · show r.congestion.mss.val = min r.congestion.mss.val (cap - 20 - rowOptions r)
    exact (Nat.min_eq_left cmssFits).symm
  · show r.agreed.send_mss.val = min r.agreed.send_mss.val (cap - 20 - rowOptions r)
    exact (Nat.min_eq_left smssFits).symm
  · intro _
    show 27 < pm.val
    have floor := h.path_floor four
    rw [pmVal, ← pathEq]
    simp only [Nat.min_def]
    split <;> omega
  · intro rb key
    rw [ver, pl rb key (rowIpVersion row)]
    have below := kept rb key
    unfold fixedHeaderLen
    exact (Nat.min_eq_left (by omega)).symm

end TcpLayerSizeRefusal
