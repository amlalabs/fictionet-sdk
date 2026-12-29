import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import FictionetLayerTcp.Groups.output_Conn_skip_sacked

/-! # `output::Conn::skip_sacked` preserves the path MSS and IPv6 wait marker -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem skip_sacked_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (fields : SendFields) (c : conn.Conn B E) :
    output.Conn.skip_sacked iR iM eR eM (SendFields.row fields c) =
      SendFields.row fields <$> output.Conn.skip_sacked iR iM eR eM c := by
  unfold output.Conn.skip_sacked
  repeat send_sim fields

theorem skip_sacked_sim {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {fields : SendFields} {x y : conn.Conn B E} (h : x = SendFields.row fields y) :
    output.Conn.skip_sacked iR iM eR eM x = SendFields.row fields <$> output.Conn.skip_sacked iR iM eR eM y := by
  subst h
  exact skip_sacked_path iR iM eR eM fields y

macro_rules
  | `(tactic| send_call $fields) => `(tactic| exact skip_sacked_sim (fields := $fields) rfl)

end TcpLayerSentFrame
