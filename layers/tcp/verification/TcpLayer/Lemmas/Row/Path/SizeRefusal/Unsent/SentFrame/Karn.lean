import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import FictionetLayerTcp.Groups.output_Conn_sent_karn

/-! # `output::Conn::sent_karn` keeps the path MSS

It neither reads nor writes `send_cold.path_mss`: run on a row with the
path MSS set, it answers the same row it answers on the original, with the
path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem sent_karn_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (c : conn.Conn B E) (s e p n : U64) :
    output.Conn.sent_karn iR iM eR eM (setPath pm c) s e p n =
      setPath pm <$> output.Conn.sent_karn iR iM eR eM c s e p n := by
  unfold output.Conn.sent_karn
  repeat path_sim pm

theorem sent_karn_sim {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} {s e p n : U64} (h : x = setPath pm y) :
    output.Conn.sent_karn iR iM eR eM x s e p n = setPath pm <$> output.Conn.sent_karn iR iM eR eM y s e p n := by
  subst h
  exact sent_karn_path iR iM eR eM pm y s e p n

macro_rules
  | `(tactic| path_call) => `(tactic| exact sent_karn_sim rfl)

end TcpLayerSentFrame
