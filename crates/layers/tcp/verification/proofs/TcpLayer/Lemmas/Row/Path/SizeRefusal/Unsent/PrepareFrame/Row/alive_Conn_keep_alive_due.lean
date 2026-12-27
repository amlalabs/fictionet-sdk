import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Read
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.alive_Conn_delete_timed_out
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.alive_Conn_owe_keep_alive
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.user_Conn_queue_active_reset
import FictionetLayerTcp.Groups.alive_Conn_owe_keep_alive
import FictionetLayerTcp.Groups.alive_Conn_keep_alive_due

/-! # `alive.Conn.keep_alive_due` keeps the path MSS

It neither reads nor writes `send_cold.path_mss` (native `crates/layers/tcp/src`):
run on a row with the path MSS set, it answers what it answers on the
original row, with the path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem alive_Conn_keep_alive_due_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (now : U64) :
    alive.Conn.keep_alive_due iR iM eR eM (setPath pm self) now =
      mapSnd (setPath pm) <$> alive.Conn.keep_alive_due iR iM eR eM self now := by
  unfold alive.Conn.keep_alive_due
  repeat frame_sim pm

theorem alive_Conn_keep_alive_due_sm {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} {now : U64} (h : x = setPath pm y) :
    alive.Conn.keep_alive_due iR iM eR eM x now = mapSnd (setPath pm) <$> alive.Conn.keep_alive_due iR iM eR eM y now := by
  subst h
  exact alive_Conn_keep_alive_due_pf iR iM eR eM pm y now

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine alive_Conn_keep_alive_due_sm ?_); exact rfl))

end TcpLayerSentFrame
