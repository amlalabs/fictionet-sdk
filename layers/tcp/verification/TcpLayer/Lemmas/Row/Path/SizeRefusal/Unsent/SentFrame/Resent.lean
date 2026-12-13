import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import FictionetLayerTcp.Groups.output_Conn_resent

/-! # `output::Conn::resent` keeps the path MSS

It neither reads nor writes `send_cold.path_mss`: run on a row with the
path MSS set, it answers the same row it answers on the original, with the
path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem resent_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (c : conn.Conn B E) (s t p : U64) :
    output.Conn.resent iR iM eR eM (setPath pm c) s t p =
      setPath pm <$> output.Conn.resent iR iM eR eM c s t p := by
  unfold output.Conn.resent
  repeat path_sim pm

theorem resent_sim {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} {s t p : U64} (h : x = setPath pm y) :
    output.Conn.resent iR iM eR eM x s t p = setPath pm <$> output.Conn.resent iR iM eR eM y s t p := by
  subst h
  exact resent_path iR iM eR eM pm y s t p

macro_rules
  | `(tactic| path_call) => `(tactic| exact resent_sim rfl)

end TcpLayerSentFrame
