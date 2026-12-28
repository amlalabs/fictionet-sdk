import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import FictionetLayerTcp.Groups.conn_Conn_rto_ms
import FictionetLayerTcp.Groups.output_Conn_sent_zwp
import FictionetLayerTcp.Groups.output_Conn_sent_probe

/-! # `output::Conn::sent_zwp` and `output::Conn::sent_probe` preserve the path MSS and IPv6 wait marker -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem sent_zwp_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (fields : SendFields) (c : conn.Conn B E) (plan : output.Plan) (e n : U64) :
    output.Conn.sent_zwp iR iM eR eM (SendFields.row fields c) plan e n =
      SendFields.row fields <$> output.Conn.sent_zwp iR iM eR eM c plan e n := by
  unfold output.Conn.sent_zwp
  repeat send_sim fields

theorem sent_zwp_sim {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {fields : SendFields} {x y : conn.Conn B E} {plan : output.Plan} {e n : U64} (h : x = SendFields.row fields y) :
    output.Conn.sent_zwp iR iM eR eM x plan e n = SendFields.row fields <$> output.Conn.sent_zwp iR iM eR eM y plan e n := by
  subst h
  exact sent_zwp_path iR iM eR eM fields y plan e n

theorem sent_probe_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (fields : SendFields) (c : conn.Conn B E) (n : U64) :
    output.Conn.sent_probe iR iM eR eM (SendFields.row fields c) n =
      SendFields.row fields <$> output.Conn.sent_probe iR iM eR eM c n := by
  unfold output.Conn.sent_probe
  rw [show conn.Conn.rto_ms iR iM eR eM (SendFields.row fields c) = conn.Conn.rto_ms iR iM eR eM c from rfl]
  refine bind_same (fun _ => ?_)
  repeat send_sim fields

theorem sent_probe_sim {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {fields : SendFields} {x y : conn.Conn B E} {n : U64} (h : x = SendFields.row fields y) :
    output.Conn.sent_probe iR iM eR eM x n = SendFields.row fields <$> output.Conn.sent_probe iR iM eR eM y n := by
  subst h
  exact sent_probe_path iR iM eR eM fields y n

macro_rules
  | `(tactic| send_call $fields) => `(tactic| exact sent_zwp_sim (fields := $fields) rfl)
  | `(tactic| path_call) => `(tactic| exact sent_zwp_sim (fields := { pathMss := some _ }) rfl)

macro_rules
  | `(tactic| send_call $fields) => `(tactic| exact sent_probe_sim (fields := $fields) rfl)
  | `(tactic| path_call) => `(tactic| exact sent_probe_sim (fields := { pathMss := some _ }) rfl)

end TcpLayerSentFrame
