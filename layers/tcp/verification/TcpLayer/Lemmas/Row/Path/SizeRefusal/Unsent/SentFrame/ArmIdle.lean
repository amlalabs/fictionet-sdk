import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import FictionetLayerTcp.Groups.alive_Conn_keep_alive_eligible
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Readers

/-! # `alive::Conn::arm_idle` keeps the path MSS

It neither reads nor writes `send_cold.path_mss`: run on a row with the
path MSS set, it answers the same row it answers on the original, with the
path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem arm_idle_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (c : conn.Conn B E) :
    alive.Conn.arm_idle iR iM eR eM (setPath pm c) =
      setPath pm <$> alive.Conn.arm_idle iR iM eR eM c := by
  unfold alive.Conn.arm_idle
  repeat path_sim pm

theorem arm_idle_sim {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} (h : x = setPath pm y) :
    alive.Conn.arm_idle iR iM eR eM x = setPath pm <$> alive.Conn.arm_idle iR iM eR eM y := by
  subst h
  exact arm_idle_path iR iM eR eM pm y

macro_rules
  | `(tactic| path_call) => `(tactic| exact arm_idle_sim rfl)

end TcpLayerSentFrame
