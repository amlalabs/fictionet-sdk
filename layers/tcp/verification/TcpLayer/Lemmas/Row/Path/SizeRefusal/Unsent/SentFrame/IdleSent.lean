import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import FictionetLayerTcp.Groups.arrive_FIN

/-! # `alive::Conn::idle_sent` keeps the path MSS

It neither reads nor writes `send_cold.path_mss`: run on a row with the
path MSS set, it answers the same row it answers on the original, with the
path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem idle_sent_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (c : conn.Conn B E) (plan : output.Plan) (now : U64) :
    alive.Conn.idle_sent iR iM eR eM (setPath pm c) plan now =
      setPath pm <$> alive.Conn.idle_sent iR iM eR eM c plan now := by
  unfold alive.Conn.idle_sent
  repeat path_sim pm

theorem idle_sent_sim {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} {plan : output.Plan} {now : U64} (h : x = setPath pm y) :
    alive.Conn.idle_sent iR iM eR eM x plan now = setPath pm <$> alive.Conn.idle_sent iR iM eR eM y plan now := by
  subst h
  exact idle_sent_path iR iM eR eM pm y plan now

macro_rules
  | `(tactic| path_call) => `(tactic| exact idle_sent_sim rfl)

end TcpLayerSentFrame
