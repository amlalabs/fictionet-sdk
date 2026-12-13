import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import FictionetLayerTcp.Groups.output_Conn_after_fin_sent

/-! # `output::Conn::after_fin_sent` keeps the path MSS

It neither reads nor writes `send_cold.path_mss`: run on a row with the
path MSS set, it answers the same row it answers on the original, with the
path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem after_fin_sent_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (c : conn.Conn B E) :
    output.Conn.after_fin_sent iR iM eR eM (setPath pm c) =
      setPath pm <$> output.Conn.after_fin_sent iR iM eR eM c := by
  unfold output.Conn.after_fin_sent
  simp only [setPath]
  split <;> exact ok_sim rfl

theorem after_fin_sent_sim {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} (h : x = setPath pm y) :
    output.Conn.after_fin_sent iR iM eR eM x = setPath pm <$> output.Conn.after_fin_sent iR iM eR eM y := by
  subst h
  exact after_fin_sent_path iR iM eR eM pm y

macro_rules
  | `(tactic| path_call) => `(tactic| exact after_fin_sent_sim rfl)

end TcpLayerSentFrame
