import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import FictionetLayerTcp.Groups.conn_COLD_DEFERRED

/-! # `conn::Conn::refresh_cold_mask` preserves the path MSS and IPv6 wait marker -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem refresh_cold_mask_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (fields : SendFields) (c : conn.Conn B E) :
    conn.Conn.refresh_cold_mask iR iM eR eM (SendFields.row fields c) =
      SendFields.row fields <$> conn.Conn.refresh_cold_mask iR iM eR eM c := by
  unfold conn.Conn.refresh_cold_mask
  repeat send_sim fields

theorem refresh_cold_mask_sim {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {fields : SendFields} {x y : conn.Conn B E} (h : x = SendFields.row fields y) :
    conn.Conn.refresh_cold_mask iR iM eR eM x = SendFields.row fields <$> conn.Conn.refresh_cold_mask iR iM eR eM y := by
  subst h
  exact refresh_cold_mask_path iR iM eR eM fields y

macro_rules
  | `(tactic| send_call $fields) => `(tactic| exact refresh_cold_mask_sim (fields := $fields) rfl)
  | `(tactic| path_call) => `(tactic| exact refresh_cold_mask_sim (fields := { pathMss := some _ }) rfl)

end TcpLayerSentFrame
