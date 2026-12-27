import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Read
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.user_Conn_seat_iss
import FictionetLayerTcp.Groups.seat_syn_iss

/-! # `seat_syn_iss` keeps the path MSS

It neither reads nor writes `send_cold.path_mss` (native `crates/layers/tcp/src`):
run on a row with the path MSS set, it answers what it answers on the
original row, with the path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem seat_syn_iss_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (row : conn.Conn B E) (key : Array U8 32#usize) {micros : Std.U64} (now : U64) :
    seat_syn_iss iR iM eR eM (setPath pm row) key micros now =
      setPath pm <$> seat_syn_iss iR iM eR eM row key micros now := by
  unfold seat_syn_iss
  repeat frame_sim pm

theorem seat_syn_iss_sm {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} {key : Array U8 32#usize} {micros : Std.U64} {now : U64} (h : x = setPath pm y) :
    seat_syn_iss iR iM eR eM x key micros now = setPath pm <$> seat_syn_iss iR iM eR eM y key micros now := by
  subst h
  exact seat_syn_iss_pf iR iM eR eM pm y key now

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine seat_syn_iss_sm ?_); exact rfl))

end TcpLayerSentFrame
