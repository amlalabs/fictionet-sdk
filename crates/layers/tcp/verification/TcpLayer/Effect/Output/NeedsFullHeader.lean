import FictionetLayerTcp.Groups.output_Conn_needs_full_header

/-! # `Conn::needs_full_header`, the one place proofs read it

`needs_full_header` checks whether a segment needs the full header path: the
SYN bit is set in the plan's flags or the `COLD_TX` bit is set in the row's
cold mask.

`needs_full_header_val` states this equation directly. This is the only file
that unfolds `output.Conn.needs_full_header`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `needs_full_header` is the SYN bit or the `COLD_TX` bit. -/
theorem needs_full_header_val (c : conn.Conn B E) (pl : output.Plan) :
    output.Conn.needs_full_header iR iM eR eM c pl =
      ok ((pl.flags &&& arrive.SYN != 0#u8) || (c.incarnation.cold_mask &&& conn.COLD_TX != 0#u8)) := by
  unfold output.Conn.needs_full_header
  simp only [lift, bind_ok]

end TcpEffect
