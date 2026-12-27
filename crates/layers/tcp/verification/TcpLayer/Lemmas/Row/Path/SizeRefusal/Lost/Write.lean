import TcpLayer.Lemmas.Row.Path.SizeRefusal.Write
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.SetPath

/-! # A size refusal that writes the path MSS alone, as a `SegmentLimitWrite`

When the send MSS and the SMSS (equal) fit the limit less the TCP header and
the options, the native write of a size refusal sets the path MSS alone
(`limit_segment_kept`): it is the `SegmentLimitWrite` whose send MSS, SMSS,
window and `owes` are the row's. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopHandshakeIcmpSpecs

set_option autoImplicit false

namespace TcpLayerSizeRefusal

theorem SegmentLimitWrite.of_setPath {B E : Type} {row : conn.Conn B E} {pm : U64}
    {cap options : Nat}
    (pmVal : pm.val = min row.send_cold.path_mss.val (cap - 20))
    (sendFits : row.agreed.send_mss.val ≤ cap - 20 - options)
    (congFits : row.congestion.mss.val ≤ cap - 20 - options) :
    SegmentLimitWrite row (TcpLayerSentFrame.setPath pm row) cap options := by
  refine ⟨pm, row.agreed.send_mss, row.congestion.mss, row.owes, pmVal,
    (Nat.min_eq_left sendFits).symm, (Nat.min_eq_left congFits).symm, Nat.le_refl _,
    Nat.le_refl _, id, id, fun owed => owed.elim id fun less => absurd less (Nat.lt_irrefl _), ?_, rfl⟩
  exact ⟨fun _ lowered => absurd lowered (lt_irrefl _),
    fun _ lowered => absurd lowered (lt_irrefl _),
    fun _ lowered => absurd lowered (lt_irrefl _), fun _ => rfl⟩

end TcpLayerSizeRefusal
