import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Recovery

/-! # The first resend starts at SND.UNA

With HighRxt at or below SND.UNA, `plan_first` starts at SND.UNA: the scoreboard holds nothing there. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSackRecovery

theorem plan_first_at_una {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {row : conn.Conn B E} {plan : output.Plan}
    (planned : output.Conn.plan_first bR bM eR eM row = ok (some plan))
    (board : TcpLayerSackInv.SackBoardInv lw row)
    (unaMax : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (rxt : row.incarnation.send_cold.rxt.val ≤ row.incarnation.send.una.val) :
    plan.seq = row.incarnation.send.una := by
  refine (plan_first_rfc _ _ _ _ lw row plan planned board.apart unaMax).2.2.1 (.inr ⟨rxt, ?_⟩)
  unfold TcpProtoSpec.SackRecovery.sacked
  rw [List.any_eq_false]
  intro run member
  have above := board.above run member
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_lt]
  omega

end TcpLayerSackRecovery
