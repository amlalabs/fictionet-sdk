import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Read
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.arrive_Conn_close_row
import FictionetLayerTcp.Groups.conn_Conn_end_time_wait

/-! # `conn.Conn.end_time_wait` keeps the path MSS

It neither reads nor writes `send_cold.path_mss` (native `crates/layers/tcp/src`):
run on a row with the path MSS set, it answers what it answers on the
original row, with the path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem conn_Conn_end_time_wait_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    conn.Conn.end_time_wait iR iM eR eM (setPath pm self) =
      setPath pm <$> conn.Conn.end_time_wait iR iM eR eM self := by
  unfold conn.Conn.end_time_wait
  repeat frame_sim pm

theorem conn_Conn_end_time_wait_sm {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E}  (h : x = setPath pm y) :
    conn.Conn.end_time_wait iR iM eR eM x = setPath pm <$> conn.Conn.end_time_wait iR iM eR eM y := by
  subst h
  exact conn_Conn_end_time_wait_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine conn_Conn_end_time_wait_sm ?_); exact rfl))

end TcpLayerSentFrame
