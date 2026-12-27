import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Read
import TcpLayer.Effect.Arrive.CloseRow
import FictionetLayerTcp.Groups.conn_Timers_NONE
import FictionetLayerTcp.Groups.arrive_Conn_close_row

/-! # `arrive.Conn.close_row` keeps the path MSS

It neither reads nor writes `send_cold.path_mss` (native `crates/layers/tcp/src`):
run on a row with the path MSS set, it answers what it answers on the
original row, with the path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem arrive_Conn_close_row_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    arrive.Conn.close_row iR iM eR eM (setPath pm self) =
      setPath pm <$> arrive.Conn.close_row iR iM eR eM self := by
  rw [TcpEffect.close_row_eq, TcpEffect.close_row_eq, map_ok']

theorem arrive_Conn_close_row_sm {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E}  (h : x = setPath pm y) :
    arrive.Conn.close_row iR iM eR eM x = setPath pm <$> arrive.Conn.close_row iR iM eR eM y := by
  subst h
  exact arrive_Conn_close_row_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine arrive_Conn_close_row_sm ?_); exact rfl))

end TcpLayerSentFrame
