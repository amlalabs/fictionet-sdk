import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Read
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.alive_Conn_flush_and_close
import FictionetLayerTcp.Groups.conn_Timers_NONE
import FictionetLayerTcp.Groups.alive_Conn_delete_timed_out

/-! # `alive.Conn.delete_timed_out` keeps the path MSS

It neither reads nor writes `send_cold.path_mss` (native `crates/layers/tcp/src`):
run on a row with the path MSS set, it answers what it answers on the
original row, with the path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem alive_Conn_delete_timed_out_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (report : conn.CloseReport) :
    alive.Conn.delete_timed_out iR iM eR eM (setPath pm self) report =
      setPath pm <$> alive.Conn.delete_timed_out iR iM eR eM self report := by
  unfold alive.Conn.delete_timed_out
  repeat frame_sim pm

theorem alive_Conn_delete_timed_out_sm {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} {report : conn.CloseReport} (h : x = setPath pm y) :
    alive.Conn.delete_timed_out iR iM eR eM x report = setPath pm <$> alive.Conn.delete_timed_out iR iM eR eM y report := by
  subst h
  exact alive_Conn_delete_timed_out_pf iR iM eR eM pm y report

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine alive_Conn_delete_timed_out_sm ?_); exact rfl))

end TcpLayerSentFrame
