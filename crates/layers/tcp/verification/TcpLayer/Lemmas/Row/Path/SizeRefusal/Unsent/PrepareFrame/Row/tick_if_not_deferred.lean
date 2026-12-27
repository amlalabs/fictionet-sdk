import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Read
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.output_Conn_tick
import FictionetLayerTcp.Groups.tick_if_not_deferred

/-! # `tick_if_not_deferred` keeps the path MSS

It neither reads nor writes `send_cold.path_mss` (native `crates/layers/tcp/src`):
run on a row with the path MSS set, it answers what it answers on the
original row, with the path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem tick_if_not_deferred_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (row : conn.Conn B E) (now : U64) :
    tick_if_not_deferred iR iM eR eM (setPath pm row) now =
      mapSnd (setPath pm) <$> tick_if_not_deferred iR iM eR eM row now := by
  unfold tick_if_not_deferred
  repeat frame_sim pm

theorem tick_if_not_deferred_sm {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} {now : U64} (h : x = setPath pm y) :
    tick_if_not_deferred iR iM eR eM x now = mapSnd (setPath pm) <$> tick_if_not_deferred iR iM eR eM y now := by
  subst h
  exact tick_if_not_deferred_pf iR iM eR eM pm y now

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine tick_if_not_deferred_sm ?_); exact rfl))

end TcpLayerSentFrame
