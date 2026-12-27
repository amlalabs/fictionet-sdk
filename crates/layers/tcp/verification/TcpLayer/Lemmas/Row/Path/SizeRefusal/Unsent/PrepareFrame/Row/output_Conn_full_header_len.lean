import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Read
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.output_Conn_outgoing
import FictionetLayerTcp.Groups.output_Conn_sack_blocks_cap
import FictionetLayerTcp.Groups.output_Conn_full_header_len

/-! # `output.Conn.full_header_len` keeps the path MSS

It neither reads nor writes `send_cold.path_mss` (native `crates/layers/tcp/src`):
run on a row with the path MSS set, it answers what it answers on the
original row.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem output_Conn_full_header_len_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (plan : output.Plan) (window : U16) (text : Usize) :
    output.Conn.full_header_len iR iM eR eM (setPath pm self) plan window text =
      output.Conn.full_header_len iR iM eR eM self plan window text := by
  have sim : output.Conn.full_header_len iR iM eR eM (setPath pm self) plan window text =
      id <$> output.Conn.full_header_len iR iM eR eM self plan window text := by
    unfold output.Conn.full_header_len
    repeat frame_sim pm
  rwa [id_map] at sim

theorem output_Conn_full_header_len_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {plan : output.Plan} {window : U16} {text : Usize} (h : ∃ pm, x = setPath pm y) :
    output.Conn.full_header_len iR iM eR eM x plan window text = output.Conn.full_header_len iR iM eR eM y plan window text := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_full_header_len_pf iR iM eR eM pm y plan window text

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_full_header_len_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_full_header_len_rd ?_)); exact ⟨_, rfl⟩))

end TcpLayerSentFrame
