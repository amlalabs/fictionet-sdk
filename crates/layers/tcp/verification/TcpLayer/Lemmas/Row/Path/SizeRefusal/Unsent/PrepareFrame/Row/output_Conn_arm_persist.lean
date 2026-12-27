import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Read
import FictionetLayerTcp.Groups.output_SWS_OVERRIDE_MS
import FictionetLayerTcp.Groups.output_Conn_arm_persist

/-! # `output.Conn.arm_persist` keeps the path MSS

It neither reads nor writes `send_cold.path_mss` (native `crates/layers/tcp/src`):
run on a row with the path MSS set, it answers what it answers on the
original row, with the path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem output_Conn_arm_persist_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (now : U64) :
    output.Conn.arm_persist iR iM eR eM (setPath pm self) now =
      setPath pm <$> output.Conn.arm_persist iR iM eR eM self now := by
  unfold output.Conn.arm_persist
  repeat frame_sim pm

theorem output_Conn_arm_persist_sm {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} {now : U64} (h : x = setPath pm y) :
    output.Conn.arm_persist iR iM eR eM x now = setPath pm <$> output.Conn.arm_persist iR iM eR eM y now := by
  subst h
  exact output_Conn_arm_persist_pf iR iM eR eM pm y now

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine output_Conn_arm_persist_sm ?_); exact rfl))

end TcpLayerSentFrame
