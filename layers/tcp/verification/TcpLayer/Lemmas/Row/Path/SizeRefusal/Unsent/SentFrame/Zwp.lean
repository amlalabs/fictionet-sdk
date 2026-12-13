import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import FictionetLayerTcp.Groups.output_Conn_sent_zwp

/-! # `output::Conn::sent_zwp` keeps the path MSS

It neither reads nor writes `send_cold.path_mss`: run on a row with the
path MSS set, it answers the same row it answers on the original, with the
path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem sent_zwp_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (c : conn.Conn B E) (plan : output.Plan) (p e n : U64) :
    output.Conn.sent_zwp iR iM eR eM (setPath pm c) plan p e n =
      setPath pm <$> output.Conn.sent_zwp iR iM eR eM c plan p e n := by
  unfold output.Conn.sent_zwp
  repeat path_sim pm

theorem sent_zwp_sim {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} {plan : output.Plan} {p e n : U64} (h : x = setPath pm y) :
    output.Conn.sent_zwp iR iM eR eM x plan p e n = setPath pm <$> output.Conn.sent_zwp iR iM eR eM y plan p e n := by
  subst h
  exact sent_zwp_path iR iM eR eM pm y plan p e n

macro_rules
  | `(tactic| path_call) => `(tactic| exact sent_zwp_sim rfl)

end TcpLayerSentFrame
