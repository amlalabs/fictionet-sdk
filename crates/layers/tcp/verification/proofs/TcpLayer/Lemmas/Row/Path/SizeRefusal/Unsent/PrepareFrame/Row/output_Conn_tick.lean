import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Read
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.alive_Conn_flush_and_close
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.alive_Conn_idle_due
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.conn_Conn_end_time_wait
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.RefreshCold
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.output_Conn_retransmit_timeout
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.output_Conn_probe_timeout
import FictionetLayerTcp.Groups.output_Conn_fin_unsent
import FictionetLayerTcp.Groups.output_Conn_tick

/-! # `output.Conn.tick` keeps the path MSS

It neither reads nor writes `send_cold.path_mss` (native `crates/layers/tcp/src`):
run on a row with the path MSS set, it answers what it answers on the
original row, with the path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem output_Conn_tick_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (now : U64) :
    output.Conn.tick iR iM eR eM (setPath pm self) now =
      setPath pm <$> output.Conn.tick iR iM eR eM self now := by
  unfold output.Conn.tick
  repeat frame_sim pm

theorem output_Conn_tick_sm {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} {now : U64} (h : x = setPath pm y) :
    output.Conn.tick iR iM eR eM x now = setPath pm <$> output.Conn.tick iR iM eR eM y now := by
  subst h
  exact output_Conn_tick_pf iR iM eR eM pm y now

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine output_Conn_tick_sm ?_); exact rfl))

end TcpLayerSentFrame
