import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Read
import FictionetLayerTcp.Groups.seq_wire
import FictionetLayerTcp.Groups.user_Conn_queue_active_reset

/-! # `user.Conn.queue_active_reset` keeps the path MSS

It neither reads nor writes `send_cold.path_mss` (native `crates/layers/tcp/src`):
run on a row with the path MSS set, it answers what it answers on the
original row, with the path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem user_Conn_queue_active_reset_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    user.Conn.queue_active_reset iR iM eR eM (setPath pm self) =
      setPath pm <$> user.Conn.queue_active_reset iR iM eR eM self := by
  unfold user.Conn.queue_active_reset
  repeat frame_sim pm

theorem user_Conn_queue_active_reset_sm {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E}  (h : x = setPath pm y) :
    user.Conn.queue_active_reset iR iM eR eM x = setPath pm <$> user.Conn.queue_active_reset iR iM eR eM y := by
  subst h
  exact user_Conn_queue_active_reset_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine user_Conn_queue_active_reset_sm ?_); exact rfl))

end TcpLayerSentFrame
