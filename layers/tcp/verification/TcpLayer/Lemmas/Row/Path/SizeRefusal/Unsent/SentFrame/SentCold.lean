import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import FictionetLayerTcp.Groups.output_Conn_sent_zwp
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Zwp
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.RefreshCold
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.RoundSent

/-! # `output::Conn::sent_cold` keeps the path MSS

It neither reads nor writes `send_cold.path_mss`: run on a row with the
path MSS set, it answers the same row it answers on the original, with the
path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem sent_cold_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (c : conn.Conn B E) (plan : output.Plan) (p e n : U64) :
    output.Conn.sent_cold iR iM eR eM (setPath pm c) plan p e n =
      setPath pm <$> output.Conn.sent_cold iR iM eR eM c plan p e n := by
  unfold output.Conn.sent_cold
  repeat path_sim pm

theorem sent_cold_sim {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} {plan : output.Plan} {p e n : U64} (h : x = setPath pm y) :
    output.Conn.sent_cold iR iM eR eM x plan p e n = setPath pm <$> output.Conn.sent_cold iR iM eR eM y plan p e n := by
  subst h
  exact sent_cold_path iR iM eR eM pm y plan p e n

macro_rules
  | `(tactic| path_call) => `(tactic| exact sent_cold_sim rfl)

end TcpLayerSentFrame
