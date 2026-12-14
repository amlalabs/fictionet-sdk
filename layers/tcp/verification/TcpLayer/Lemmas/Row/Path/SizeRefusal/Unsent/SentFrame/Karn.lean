import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import FictionetLayerTcp.Groups.output_Conn_sent_karn

/-! # `output::Conn::sent_karn` preserves the path MSS and IPv6 wait marker -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem sent_karn_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (fields : SendFields) (c : conn.Conn B E) (s e p n : U64) :
    output.Conn.sent_karn iR iM eR eM (SendFields.row fields c) s e p n =
      SendFields.row fields <$> output.Conn.sent_karn iR iM eR eM c s e p n := by
  unfold output.Conn.sent_karn
  repeat send_sim fields

theorem sent_karn_sim {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {fields : SendFields} {x y : conn.Conn B E} {s e p n : U64} (h : x = SendFields.row fields y) :
    output.Conn.sent_karn iR iM eR eM x s e p n = SendFields.row fields <$> output.Conn.sent_karn iR iM eR eM y s e p n := by
  subst h
  exact sent_karn_path iR iM eR eM fields y s e p n

macro_rules
  | `(tactic| send_call $fields) => `(tactic| exact sent_karn_sim (fields := $fields) rfl)
  | `(tactic| path_call) => `(tactic| exact sent_karn_sim (fields := { pathMss := some _ }) rfl)

end TcpLayerSentFrame
