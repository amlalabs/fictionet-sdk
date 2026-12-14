import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import FictionetLayerTcp.Groups.output_Conn_resent

/-! # `output::Conn::resent` preserves the path MSS and IPv6 wait marker -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem resent_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (fields : SendFields) (c : conn.Conn B E) (s t p : U64) :
    output.Conn.resent iR iM eR eM (SendFields.row fields c) s t p =
      SendFields.row fields <$> output.Conn.resent iR iM eR eM c s t p := by
  unfold output.Conn.resent
  repeat send_sim fields

theorem resent_sim {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {fields : SendFields} {x y : conn.Conn B E} {s t p : U64} (h : x = SendFields.row fields y) :
    output.Conn.resent iR iM eR eM x s t p = SendFields.row fields <$> output.Conn.resent iR iM eR eM y s t p := by
  subst h
  exact resent_path iR iM eR eM fields y s t p

macro_rules
  | `(tactic| send_call $fields) => `(tactic| exact resent_sim (fields := $fields) rfl)
  | `(tactic| path_call) => `(tactic| exact resent_sim (fields := { pathMss := some _ }) rfl)

end TcpLayerSentFrame
