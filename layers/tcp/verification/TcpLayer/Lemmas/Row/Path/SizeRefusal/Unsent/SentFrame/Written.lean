import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PathOnly
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.SetPath

/-! # The row a size refusal writes, as `setPath`

When a size refusal keeps the send MSS and the `owes` flag, the written row is
the old row with only its path MSS set (`SegmentLimitWrite.path_only`), so the
frames of `Conn::sent` and the refusal apply to it.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem written_eq_setPath {B E : Type} {row after : conn.Conn B E} {cap options : Nat}
    (write : TcpLayerSizeRefusal.SegmentLimitWrite row after cap options)
    (smssLe : row.congestion.mss.val ≤ row.agreed.send_mss.val)
    (kept : after.agreed.send_mss = row.agreed.send_mss)
    (owes : after.owes = row.owes) :
    after = setPath after.incarnation.send_cold.path_mss row := by
  have h := write.path_only smssLe kept
  rw [owes] at h
  exact h

end TcpLayerSentFrame
