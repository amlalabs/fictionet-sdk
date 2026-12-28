import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import FictionetLayerTcp.Groups.seq_sub0
import FictionetLayerTcp.Groups.alive_Conn_keep_alive_eligible
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Readers
import FictionetLayerTcp.Groups.alive_Conn_arm_idle

/-! # `alive::Conn::arm_idle` preserves the path MSS and IPv6 wait marker -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem arm_idle_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (fields : SendFields) (c : conn.Conn B E) :
    alive.Conn.arm_idle iR iM eR eM (SendFields.row fields c) =
      SendFields.row fields <$> alive.Conn.arm_idle iR iM eR eM c := by
  unfold alive.Conn.arm_idle
  repeat send_sim fields

theorem arm_idle_sim {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {fields : SendFields} {x y : conn.Conn B E} (h : x = SendFields.row fields y) :
    alive.Conn.arm_idle iR iM eR eM x = SendFields.row fields <$> alive.Conn.arm_idle iR iM eR eM y := by
  subst h
  exact arm_idle_path iR iM eR eM fields y

macro_rules
  | `(tactic| send_call $fields) => `(tactic| exact arm_idle_sim (fields := $fields) rfl)
  | `(tactic| path_call) => `(tactic| exact arm_idle_sim (fields := { pathMss := some _ }) rfl)

end TcpLayerSentFrame
