import TcpLayer.Lemmas.Sack.SendCursorSent
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits

/-! # Where the next segment starts after a prepared one went (`SendCursor.after_emit`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersRowEmit (SentCorePreserved)
open TcpLayerTopTimersRowEmitResidual (PlanFlagFacts)

set_option autoImplicit false

namespace TcpLayerSackInv

theorem SendCursor.after_emit {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {row out : conn.Conn B E} {built : output.Built} {now : U64}
    (old : SendCursor lw row) (board : SackBoardInv lw row)
    (plan : PlanFlagFacts row built.plan) (kept : SentCorePreserved row out)
    (started : row.send.iss.val ≤ row.send.max.val) (run : output.Conn.sent iR iM eR eM row built now = ok out) :
    SendCursor lw out :=
  old.after_sent board (Or.rec (fun syn => (plan.synSent_only syn).1) plan.synRecv_no_text)
    (fun unanswered => by
      change out.incarnation.state = _ ∨ out.incarnation.state = _ at unanswered
      rcases kept.state_step with same | ⟨-, moved⟩ | ⟨-, moved⟩ | ⟨-, moved⟩
      · exact .of_state same unanswered
      all_goals rw [moved] at unanswered; simp at unanswered)
    kept.send_iss_eq started run

end TcpLayerSackInv
