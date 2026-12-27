import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Read
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.alive_Conn_delete_timed_out
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.arrive_Conn_passive_back_to_listen
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.conn_Conn_clear_limited_transmit
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.PutOff
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.RefreshCold
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.output_Conn_backoff_waiting_first
import FictionetLayerTcp.Groups.output_Conn_backoff_waiting_first
import FictionetLayerTcp.Groups.output_Conn_retransmit_timeout

/-! # `output.Conn.retransmit_timeout` keeps the path MSS

It neither reads nor writes `send_cold.path_mss` (native `crates/layers/tcp/src`):
run on a row with the path MSS set, it answers what it answers on the
original row, with the path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem output_Conn_retransmit_timeout_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (now : U64) :
    output.Conn.retransmit_timeout iR iM eR eM (setPath pm self) now =
      setPath pm <$> output.Conn.retransmit_timeout iR iM eR eM self now := by
  unfold output.Conn.retransmit_timeout
  repeat frame_sim pm

theorem output_Conn_retransmit_timeout_sm {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} {now : U64} (h : x = setPath pm y) :
    output.Conn.retransmit_timeout iR iM eR eM x now = setPath pm <$> output.Conn.retransmit_timeout iR iM eR eM y now := by
  subst h
  exact output_Conn_retransmit_timeout_pf iR iM eR eM pm y now

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine output_Conn_retransmit_timeout_sm ?_); exact rfl))

end TcpLayerSentFrame
