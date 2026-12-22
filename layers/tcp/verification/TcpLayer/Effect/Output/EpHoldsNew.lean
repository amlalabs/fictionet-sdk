import FictionetLayerTcp.Groups.output_Conn_ep_repairing
import TcpLayer.Effect.Output.EpRepairing
import FictionetLayerTcp.Groups.output_Conn_ep_holds_new

/-! # `Conn::ep_holds_new`, the one place proofs read it

`ep_holds_new` decides whether new transmissions are held back by the current
recovery episode: the segment budget is spent or `ep_repairing` holds.

`ep_holds_new_spec` states this equation directly using `ep_repairing_spec`.
This is the only file that unfolds `output.Conn.ep_holds_new`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The effect lemma of `ep_holds_new`, the only proof that unfolds it. -/
theorem ep_holds_new_spec (c : conn.Conn B E) :
    output.Conn.ep_holds_new iR iM eR eM c =
      ok (decide (c.incarnation.send_cold.ep_seg_sent ≥ c.incarnation.send_cold.ep_seg_budget) ||
        episodeRepairing c) := by
  unfold output.Conn.ep_holds_new
  rw [ep_repairing_spec, bind_ok]

end TcpEffect
