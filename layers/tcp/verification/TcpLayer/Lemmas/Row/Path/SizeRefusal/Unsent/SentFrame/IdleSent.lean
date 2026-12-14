import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import FictionetLayerTcp.Groups.arrive_FIN

/-! # `alive::Conn::idle_sent` preserves the path MSS and IPv6 wait marker -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem idle_sent_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (fields : SendFields) (c : conn.Conn B E) (plan : output.Plan) (now : U64) :
    alive.Conn.idle_sent iR iM eR eM (SendFields.row fields c) plan now =
      SendFields.row fields <$> alive.Conn.idle_sent iR iM eR eM c plan now := by
  unfold alive.Conn.idle_sent
  repeat send_sim fields

theorem idle_sent_sim {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {fields : SendFields} {x y : conn.Conn B E} {plan : output.Plan} {now : U64} (h : x = SendFields.row fields y) :
    alive.Conn.idle_sent iR iM eR eM x plan now = SendFields.row fields <$> alive.Conn.idle_sent iR iM eR eM y plan now := by
  subst h
  exact idle_sent_path iR iM eR eM fields y plan now

macro_rules
  | `(tactic| send_call $fields) => `(tactic| exact idle_sent_sim (fields := $fields) rfl)
  | `(tactic| path_call) => `(tactic| exact idle_sent_sim (fields := { pathMss := some _ }) rfl)

end TcpLayerSentFrame
