import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import FictionetLayerTcp.Groups.output_Conn_after_fin_sent

/-! # `output::Conn::after_fin_sent` preserves the path MSS and IPv6 wait marker -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem after_fin_sent_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (fields : SendFields) (c : conn.Conn B E) :
    output.Conn.after_fin_sent iR iM eR eM (SendFields.row fields c) =
      SendFields.row fields <$> output.Conn.after_fin_sent iR iM eR eM c := by
  unfold output.Conn.after_fin_sent
  simp only [SendFields.row]
  split <;> exact ok_sim rfl

theorem after_fin_sent_sim {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {fields : SendFields} {x y : conn.Conn B E} (h : x = SendFields.row fields y) :
    output.Conn.after_fin_sent iR iM eR eM x = SendFields.row fields <$> output.Conn.after_fin_sent iR iM eR eM y := by
  subst h
  exact after_fin_sent_path iR iM eR eM fields y

macro_rules
  | `(tactic| send_call $fields) => `(tactic| exact after_fin_sent_sim (fields := $fields) rfl)
  | `(tactic| path_call) => `(tactic| exact after_fin_sent_sim (fields := { pathMss := some _ }) rfl)

end TcpLayerSentFrame
