import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import FictionetLayerTcp.Groups.output_Conn_sent_zwp
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Zwp
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.RefreshCold
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.RoundSent
import FictionetLayerTcp.Groups.output_Conn_sent_cold

/-! # `output::Conn::sent_cold` preserves the path MSS and IPv6 wait marker -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem sent_cold_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (fields : SendFields) (c : conn.Conn B E) (plan : output.Plan) (p e n : U64) :
    output.Conn.sent_cold iR iM eR eM (SendFields.row fields c) plan p e n =
      SendFields.row fields <$> output.Conn.sent_cold iR iM eR eM c plan p e n := by
  unfold output.Conn.sent_cold
  repeat send_sim fields

theorem sent_cold_sim {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {fields : SendFields} {x y : conn.Conn B E} {plan : output.Plan} {p e n : U64} (h : x = SendFields.row fields y) :
    output.Conn.sent_cold iR iM eR eM x plan p e n = SendFields.row fields <$> output.Conn.sent_cold iR iM eR eM y plan p e n := by
  subst h
  exact sent_cold_path iR iM eR eM fields y plan p e n

macro_rules
  | `(tactic| send_call $fields) => `(tactic| exact sent_cold_sim (fields := $fields) rfl)
  | `(tactic| path_call) => `(tactic| exact sent_cold_sim (fields := { pathMss := some _ }) rfl)

end TcpLayerSentFrame
