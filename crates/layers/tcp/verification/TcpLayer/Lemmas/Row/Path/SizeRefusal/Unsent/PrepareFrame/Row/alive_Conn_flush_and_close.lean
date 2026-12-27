import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Read
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.arrive_Conn_close_row
import FictionetLayerTcp.Groups.conn_Timers_NONE
import FictionetLayerTcp.Groups.alive_Conn_flush_and_close

/-! # `alive.Conn.flush_and_close` keeps the path MSS

It neither reads nor writes `send_cold.path_mss` (native `crates/layers/tcp/src`):
run on a row with the path MSS set, it answers what it answers on the
original row, with the path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem alive_Conn_flush_and_close_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    alive.Conn.flush_and_close iR iM eR eM (setPath pm self) =
      setPath pm <$> alive.Conn.flush_and_close iR iM eR eM self := by
  unfold alive.Conn.flush_and_close
  repeat frame_sim pm

theorem alive_Conn_flush_and_close_sm {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E}  (h : x = setPath pm y) :
    alive.Conn.flush_and_close iR iM eR eM x = setPath pm <$> alive.Conn.flush_and_close iR iM eR eM y := by
  subst h
  exact alive_Conn_flush_and_close_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine alive_Conn_flush_and_close_sm ?_); exact rfl))

end TcpLayerSentFrame
