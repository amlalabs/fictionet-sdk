import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import FictionetLayerTcp.Groups.arrive_Conn_offered_syn

/-! # `arrive::Conn::offered_syn` preserves the path MSS and IPv6 wait marker -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem offered_syn_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (fields : SendFields) (c : conn.Conn B E) (w : U16) :
    arrive.Conn.offered_syn iR iM eR eM (SendFields.row fields c) w =
      SendFields.row fields <$> arrive.Conn.offered_syn iR iM eR eM c w := by
  unfold arrive.Conn.offered_syn
  repeat send_sim fields

theorem offered_syn_sim {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {fields : SendFields} {x y : conn.Conn B E} {w : U16} (h : x = SendFields.row fields y) :
    arrive.Conn.offered_syn iR iM eR eM x w = SendFields.row fields <$> arrive.Conn.offered_syn iR iM eR eM y w := by
  subst h
  exact offered_syn_path iR iM eR eM fields y w

macro_rules
  | `(tactic| send_call $fields) => `(tactic| exact offered_syn_sim (fields := $fields) rfl)
  | `(tactic| path_call) => `(tactic| exact offered_syn_sim (fields := { pathMss := some _ }) rfl)

end TcpLayerSentFrame
