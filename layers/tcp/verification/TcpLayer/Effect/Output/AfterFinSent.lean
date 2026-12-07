import FictionetLayerTcp.Groups.output_Conn_after_fin_sent

/-! # `Conn::after_fin_sent`, the one place proofs read it

`after_fin_sent` advances the connection state after a FIN is emitted:
SYN-RECEIVED (clearing any saved TIME-WAIT reopen state) and ESTABLISHED move
to FIN-WAIT-1, CLOSE-WAIT moves to LAST-ACK, and every other state stays as it
was.

`after_fin_sent_spec` states this equation directly. This is the only file that
unfolds `output.Conn.after_fin_sent`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The effect lemma of `after_fin_sent`, the only proof that unfolds it. -/
theorem after_fin_sent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    output.Conn.after_fin_sent bR bM eR eM row =
      ok { row with
        incarnation.state := match row.incarnation.state with
          | .SynReceived | .Established => conn.State.FinWait1
          | .CloseWait => conn.State.LastAck
          | s => s
        reopen := match row.incarnation.state with
          | .SynReceived => if row.reopen.from_tw then
              { row.reopen with saved := none, from_tw := false }
            else row.reopen
          | _ => row.reopen } := by
  unfold output.Conn.after_fin_sent
  have unchanged (state : conn.State) (eq : row.incarnation.state = state) :
      { row with incarnation.state := state } = row := by
    rw [← eq]
  cases value : row.incarnation.state <;> simp only
  all_goals first
    | exact congrArg ok (unchanged _ value).symm
    | cases row.reopen.from_tw <;> simp

end TcpEffect
