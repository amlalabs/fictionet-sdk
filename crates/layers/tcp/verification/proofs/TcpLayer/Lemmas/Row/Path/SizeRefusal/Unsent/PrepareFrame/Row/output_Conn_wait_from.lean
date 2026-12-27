import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Read
import FictionetLayerTcp.Groups.output_Conn_wait_from

/-! # `output.Conn.wait_from` keeps the path MSS

It neither reads nor writes `send_cold.path_mss` (native `crates/layers/tcp/src`):
run on a row with the path MSS set, it answers what it answers on the
original row, with the path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem output_Conn_wait_from_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (since : U64) :
    output.Conn.wait_from iR iM eR eM (setPath pm self) since =
      setPath pm <$> output.Conn.wait_from iR iM eR eM self since := by
  unfold output.Conn.wait_from
  repeat frame_sim pm

theorem output_Conn_wait_from_sm {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {pm : U64} {x y : conn.Conn B E} {since : U64} (h : x = setPath pm y) :
    output.Conn.wait_from iR iM eR eM x since = setPath pm <$> output.Conn.wait_from iR iM eR eM y since := by
  subst h
  exact output_Conn_wait_from_pf iR iM eR eM pm y since

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine output_Conn_wait_from_sm ?_); exact rfl))

end TcpLayerSentFrame
