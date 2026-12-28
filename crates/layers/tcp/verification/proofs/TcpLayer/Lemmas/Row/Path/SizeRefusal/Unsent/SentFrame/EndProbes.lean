import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import FictionetLayerTcp.Groups.alive_Conn_end_probes

/-! # `alive::Conn::end_probes` preserves the path MSS and IPv6 wait marker -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem end_probes_sim {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {fields : SendFields} {x y : conn.Conn B E} (h : x = SendFields.row fields y) :
    alive.Conn.end_probes iR iM eR eM x = SendFields.row fields <$> alive.Conn.end_probes iR iM eR eM y := by
  subst h
  exact ok_sim rfl

macro_rules
  | `(tactic| send_call $fields) => `(tactic| exact end_probes_sim (fields := $fields) rfl)

end TcpLayerSentFrame
