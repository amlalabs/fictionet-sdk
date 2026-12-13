import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import FictionetLayerTcp.Groups.conn_COLD_DEFERRED

/-! # `conn::Conn::refresh_cold_mask` keeps the path MSS

It neither reads nor writes `send_cold.path_mss`: run on a row with the
path MSS set, it answers the same row it answers on the original, with the
path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem refresh_cold_mask_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (c : conn.Conn B E) :
    conn.Conn.refresh_cold_mask iR iM eR eM (setPath pm c) =
      setPath pm <$> conn.Conn.refresh_cold_mask iR iM eR eM c := by
  unfold conn.Conn.refresh_cold_mask
  repeat path_sim pm

theorem refresh_cold_mask_sim {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} (h : x = setPath pm y) :
    conn.Conn.refresh_cold_mask iR iM eR eM x = setPath pm <$> conn.Conn.refresh_cold_mask iR iM eR eM y := by
  subst h
  exact refresh_cold_mask_path iR iM eR eM pm y

macro_rules
  | `(tactic| path_call) => `(tactic| exact refresh_cold_mask_sim rfl)

end TcpLayerSentFrame
