import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import FictionetLayerTcp.Groups.arrive_Conn_offered_syn

/-! # `arrive::Conn::offered_syn` keeps the path MSS

It neither reads nor writes `send_cold.path_mss`: run on a row with the
path MSS set, it answers the same row it answers on the original, with the
path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem offered_syn_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (c : conn.Conn B E) (w : U16) :
    arrive.Conn.offered_syn iR iM eR eM (setPath pm c) w =
      setPath pm <$> arrive.Conn.offered_syn iR iM eR eM c w := by
  unfold arrive.Conn.offered_syn
  repeat path_sim pm

theorem offered_syn_sim {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} {w : U16} (h : x = setPath pm y) :
    arrive.Conn.offered_syn iR iM eR eM x w = setPath pm <$> arrive.Conn.offered_syn iR iM eR eM y w := by
  subst h
  exact offered_syn_path iR iM eR eM pm y w

macro_rules
  | `(tactic| path_call) => `(tactic| exact offered_syn_sim rfl)

end TcpLayerSentFrame
