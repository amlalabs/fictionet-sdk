import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Read
import FictionetLayerTcp.Groups.user_Conn_seat_iss

/-! # `user.Conn.seat_iss` keeps the path MSS

It neither reads nor writes `send_cold.path_mss` (native `crates/layers/tcp/src`):
run on a row with the path MSS set, it answers what it answers on the
original row, with the path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem user_Conn_seat_iss_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (iss : U32) :
    user.Conn.seat_iss iR iM eR eM (setPath pm self) iss =
      setPath pm <$> user.Conn.seat_iss iR iM eR eM self iss := by
  unfold user.Conn.seat_iss
  repeat frame_sim pm

theorem user_Conn_seat_iss_sm {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} {iss : U32} (h : x = setPath pm y) :
    user.Conn.seat_iss iR iM eR eM x iss = setPath pm <$> user.Conn.seat_iss iR iM eR eM y iss := by
  subst h
  exact user_Conn_seat_iss_pf iR iM eR eM pm y iss

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine user_Conn_seat_iss_sm ?_); exact rfl))

end TcpLayerSentFrame
