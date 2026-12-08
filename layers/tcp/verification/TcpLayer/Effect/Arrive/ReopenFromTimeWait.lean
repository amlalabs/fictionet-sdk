import FictionetLayerTcp.Groups.conn_MIN_R2_SYN_MS

/-! The effects of reopening a TIME-WAIT row, with the device MTU or the
standalone default. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The standalone reopen takes the default device MSS. -/
theorem reopen_from_time_wait_eq (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (ends : conn.Ends) (now : U64) :
    arrive.Conn.reopen_from_time_wait iR iM eR eM row decoded seg ends now =
      arrive.Conn.reopen_from_time_wait_with_mtu iR iM eR eM row decoded seg ends now 0#u32 := rfl

/-- Reopening accepts the SYN on a fresh incarnation and keeps the old
incarnation for restoration. -/
theorem reopen_from_time_wait_with_mtu_eq (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (ends : conn.Ends) (now : U64) (mtu : U32) :
    arrive.Conn.reopen_from_time_wait_with_mtu iR iM eR eM row decoded seg ends now mtu = (do
      let empty ← conn.Incarnation.EMPTY
      let accepted ← user.Conn.accept_syn_with_mtu iR iM eR eM
        { row with incarnation := empty, recovery_exit := none } decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted seg ends now mtu
      conn.Conn.refresh_cold_mask iR iM eR eM
        { accepted with
          incarnation.opened := .Active
          reopen := { saved := some row.incarnation, from_tw := true,
            prev_max := row.incarnation.send.max } }) := rfl

end TcpEffect
