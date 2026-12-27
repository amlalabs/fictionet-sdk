import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.ArmIdle
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Readers
import FictionetLayerTcp.Groups.alive_Conn_put_off

/-! # `alive::Conn::put_off` preserves the path MSS and IPv6 wait marker -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem put_off_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (fields : SendFields) (c : conn.Conn B E) (waits : Bool) :
    alive.Conn.put_off iR iM eR eM (SendFields.row fields c) waits =
      SendFields.row fields <$> alive.Conn.put_off iR iM eR eM c waits := by
  unfold alive.Conn.put_off
  repeat send_sim fields

theorem put_off_sim {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {fields : SendFields} {x y : conn.Conn B E} {waits : Bool} (h : x = SendFields.row fields y) :
    alive.Conn.put_off iR iM eR eM x waits = SendFields.row fields <$> alive.Conn.put_off iR iM eR eM y waits := by
  subst h
  exact put_off_path iR iM eR eM fields y waits

macro_rules
  | `(tactic| send_call $fields) => `(tactic| exact put_off_sim (fields := $fields) rfl)
  | `(tactic| path_call) => `(tactic| exact put_off_sim (fields := { pathMss := some _ }) rfl)

end TcpLayerSentFrame
