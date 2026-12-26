import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Read
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.conn_Conn_owes_nothing
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.output_Conn_build
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.output_Conn_hold
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.output_Conn_plan
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.output_Conn_restart_after_idle
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.output_Conn_resume_wait
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.seat_syn_iss
import FictionetLayerTcp.Groups.PLAN_AGAIN

/-! # `plan_row` keeps the path MSS

It neither reads nor writes `send_cold.path_mss` (native `layers/tcp/src`):
run on a row with the path MSS set, it answers what it answers on the
original row, with the path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem plan_row_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (row : conn.Conn B E) (key : Array U8 32#usize) (built : output.Built) (now : U64) :
    plan_row iR iM eR eM (setPath pm row) key built now =
      mapMid (setPath pm) <$> plan_row iR iM eR eM row key built now := by
  unfold plan_row
  repeat frame_sim pm

theorem plan_row_sm {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} {key : Array U8 32#usize} {built : output.Built} {now : U64} (h : x = setPath pm y) :
    plan_row iR iM eR eM x key built now = mapMid (setPath pm) <$> plan_row iR iM eR eM y key built now := by
  subst h
  exact plan_row_pf iR iM eR eM pm y key built now

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine plan_row_sm ?_); exact rfl))

end TcpLayerSentFrame
