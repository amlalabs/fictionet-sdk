import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Read
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.ArmIdle
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.alive_Conn_owe_keep_alive
import FictionetLayerTcp.Groups.output_Conn_backoff_waiting_first

/-! # `output.Conn.backoff_waiting_first` keeps the path MSS

It neither reads nor writes `send_cold.path_mss` (native `crates/layers/tcp/src`):
run on a row with the path MSS set, it answers what it answers on the
original row, with the path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem output_Conn_backoff_waiting_first_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (now : U64) (syn : Bool) :
    output.Conn.backoff_waiting_first iR iM eR eM (setPath pm self) now syn =
      setPath pm <$> output.Conn.backoff_waiting_first iR iM eR eM self now syn := by
  unfold output.Conn.backoff_waiting_first
  repeat frame_sim pm

theorem output_Conn_backoff_waiting_first_sm {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} {now : U64} {syn : Bool} (h : x = setPath pm y) :
    output.Conn.backoff_waiting_first iR iM eR eM x now syn = setPath pm <$> output.Conn.backoff_waiting_first iR iM eR eM y now syn := by
  subst h
  exact output_Conn_backoff_waiting_first_pf iR iM eR eM pm y now syn

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine output_Conn_backoff_waiting_first_sm ?_); exact rfl))

end TcpLayerSentFrame
