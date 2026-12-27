import TcpLayer.Lemmas.Row.Path.SizeRefusal.Kept.Run
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Write
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Timer.SmallLimit

/-! # A size refusal that keeps the send MSS writes the path MSS alone

`limit_segment_not_lowered`: a run of `limit_segment` with `Limit::Segment
cap` that leaves the send MSS where it was, on a row whose SMSS is its send
MSS, is `setPath pm` for some path MSS `pm` (native `crates/layers/tcp/src/icmp.rs`):
a limit too small for a segment leaves the row as it was, and a larger one
writes the path MSS alone (`limit_segment_kept`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSizeRefusal

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem limit_segment_not_lowered (self : conn.Conn B E) (cap : U32) (after : conn.Conn B E)
    (run : icmp.Conn.limit_segment iR iM eR eM self (.Segment cap) 0#u16 0#u16 = ok after)
    (kept : ¬ after.incarnation.agreed.send_mss < self.incarnation.agreed.send_mss)
    (congEq : self.incarnation.congestion.mss = self.incarnation.agreed.send_mss) :
    ∃ pm : U64, after = TcpLayerSentFrame.setPath pm self := by
  by_cases big : 48 ≤ cap.val - 20
  · have sendFits : self.incarnation.agreed.send_mss.val + (segmentOptions self).val ≤
        cap.val - 20 := by
      rcases (limit_segment_effect iR iM eR eM self cap 0#u16 0#u16 after run).write with
        ⟨_, small⟩ | ⟨_, write⟩
      · omega
      · have smss := write.send_mss_val
        have notLower : ¬ after.incarnation.agreed.send_mss.val <
            self.incarnation.agreed.send_mss.val := kept
        have sameSelf : self.agreed.send_mss.val = self.incarnation.agreed.send_mss.val := rfl
        have sameAfter : after.agreed.send_mss.val = after.incarnation.agreed.send_mss.val := rfl
        rw [segmentOptions_val]
        cases hs : self.incarnation.agreed.stamps <;> rw [hs] at smss <;> simp only at smss ⊢ <;>
          omega
    have congFits : self.incarnation.congestion.mss.val + (segmentOptions self).val ≤
        cap.val - 20 := by
      rw [congEq]; exact sendFits
    obtain ⟨pm, _, keptRun⟩ := limit_segment_kept iR iM eR eM self cap 0#u16 0#u16 big sendFits
      congFits
    have same := congrArg Result.match (run.symm.trans keptRun)
    exact ⟨pm, by simpa using same⟩
  · have same : self = after := by
      have := congrArg Result.match
        ((limit_segment_small iR iM eR eM self cap 0#u16 0#u16 (by omega)).symm.trans run)
      simpa using this
    subst same
    exact ⟨self.incarnation.send_cold.path_mss, rfl⟩

end TcpLayerSizeRefusal
