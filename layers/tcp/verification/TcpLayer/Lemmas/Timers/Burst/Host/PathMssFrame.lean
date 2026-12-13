import FictionetLayerTcp

/-! # The segment builder's window and header test do not read the path MSS

`Conn::window_field` and `Conn::needs_full_header` (output.rs) do not read
`send_cold.path_mss`: the path MSS is read only by `send_mss_for` (arrive.rs) and the
ICMP path code (icmp.rs). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersBurstHost

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem window_field_path_mss (c : conn.Conn B E) (p : U64) (flags : U8) :
    output.Conn.window_field iR iM eR eM { c with incarnation.send_cold.path_mss := p } flags =
      output.Conn.window_field iR iM eR eM c flags := by
  rfl

theorem needs_full_header_path_mss (c : conn.Conn B E) (p : U64) (plan : output.Plan) :
    output.Conn.needs_full_header iR iM eR eM { c with incarnation.send_cold.path_mss := p } plan =
      output.Conn.needs_full_header iR iM eR eM c plan := by
  rfl

end TcpLayerTopTimersBurstHost
