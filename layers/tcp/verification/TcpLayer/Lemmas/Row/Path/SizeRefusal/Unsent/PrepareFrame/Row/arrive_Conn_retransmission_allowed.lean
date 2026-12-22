import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Read
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.arrive_Conn_check_retrans_r1_r2
import FictionetLayerTcp.Groups.arrive_Conn_check_retrans_r1_r2
import FictionetLayerTcp.Groups.arrive_Conn_retransmission_allowed

/-! # `arrive.Conn.retransmission_allowed` keeps the path MSS

It neither reads nor writes `send_cold.path_mss` (native `layers/tcp/src`):
run on a row with the path MSS set, it answers what it answers on the
original row, with the path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem arrive_Conn_retransmission_allowed_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (flags : U8) (now : U64) :
    arrive.Conn.retransmission_allowed iR iM eR eM (setPath pm self) flags now =
      mapSnd (setPath pm) <$> arrive.Conn.retransmission_allowed iR iM eR eM self flags now := by
  unfold arrive.Conn.retransmission_allowed
  repeat frame_sim pm

theorem arrive_Conn_retransmission_allowed_sm {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} {flags : U8} {now : U64} (h : x = setPath pm y) :
    arrive.Conn.retransmission_allowed iR iM eR eM x flags now = mapSnd (setPath pm) <$> arrive.Conn.retransmission_allowed iR iM eR eM y flags now := by
  subst h
  exact arrive_Conn_retransmission_allowed_pf iR iM eR eM pm y flags now

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine arrive_Conn_retransmission_allowed_sm ?_); exact rfl))

end TcpLayerSentFrame
