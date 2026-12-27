import TcpLayer.Effect.User.OpenActive
import TcpLayer.Lemmas.Frame.Outer.UserConnStartSending
import TcpLayer.Lemmas.Frame.Outer.ConnConnRefreshColdMask

/-! # `user.Conn.open_active` clears the row's listener port

An active OPEN that is taken writes `listener_port := none` before
`start_sending`, and `start_sending` and `refresh_cold_mask` keep it: the row
it answers has no listener port (`activeRow`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem user_Conn_open_active_listener_none
    {B : Type}
    {E : Type}
    (iR : core.convert.AsRef B (Slice Std.U8))
    (iM : core.convert.AsMut B (Slice Std.U8))
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (ends : conn.Ends) (now generation : Std.U64) {row' : conn.Conn B E}
    (run : user.Conn.open_active iR iM eR eM self ends now generation = ok (.Ok (), row')) :
    row'.listener_port = none := by
  cases TcpEffect.open_active_to_run iR iM eR eM run with
  | opened _ _ _ _ _ _ startSending _ _ refreshColdMask =>
    have started := (user_Conn_start_sending_out iR iM eR eM _ (m := none) ⟨rfl, rfl, fun _ h => (nomatch h), Or.inl rfl⟩).run _ startSending
    have refreshed := (conn_Conn_refresh_cold_mask_out iR iM eR eM _ (m := none) ⟨rfl, rfl, fun _ h => (nomatch h), Or.inl rfl⟩).run _ refreshColdMask
    exact refreshed.2.1.trans started.2.1

end TcpLayerOuter
