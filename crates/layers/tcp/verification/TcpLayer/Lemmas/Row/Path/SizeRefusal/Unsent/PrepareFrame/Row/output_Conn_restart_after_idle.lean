import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Read
import FictionetLayerTcp.Groups.output_Conn_restart_after_idle

/-! # `output.Conn.restart_after_idle` keeps the path MSS

It neither reads nor writes `send_cold.path_mss` (native `crates/layers/tcp/src`):
run on a row with the path MSS set, it answers what it answers on the
original row, with the path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem output_Conn_restart_after_idle_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (now : U64) :
    output.Conn.restart_after_idle iR iM eR eM (setPath pm self) now =
      mapSnd (setPath pm) <$> output.Conn.restart_after_idle iR iM eR eM self now := by
  unfold output.Conn.restart_after_idle
  repeat frame_sim pm

theorem output_Conn_restart_after_idle_sm {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} {now : U64} (h : x = setPath pm y) :
    output.Conn.restart_after_idle iR iM eR eM x now = mapSnd (setPath pm) <$> output.Conn.restart_after_idle iR iM eR eM y now := by
  subst h
  exact output_Conn_restart_after_idle_pf iR iM eR eM pm y now

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine output_Conn_restart_after_idle_sm ?_); exact rfl))

end TcpLayerSentFrame
