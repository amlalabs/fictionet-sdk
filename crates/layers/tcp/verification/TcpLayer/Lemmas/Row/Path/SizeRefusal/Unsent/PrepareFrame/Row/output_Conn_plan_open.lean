import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Read
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Row.output_Conn_plan_path_retry
import FictionetLayerTcp.Groups.output_Conn_plan_syn
import FictionetLayerTcp.Groups.output_Conn_plan_open

/-! # `output.Conn.plan_open` keeps the path MSS

It neither reads nor writes `send_cold.path_mss` (native `crates/layers/tcp/src`):
run on a row with the path MSS set, it answers what it answers on the
original row.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem output_Conn_plan_open_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    output.Conn.plan_open iR iM eR eM (setPath pm self) =
      output.Conn.plan_open iR iM eR eM self := by
  have sim : output.Conn.plan_open iR iM eR eM (setPath pm self) =
      id <$> output.Conn.plan_open iR iM eR eM self := by
    unfold output.Conn.plan_open
    repeat frame_sim pm
  rwa [id_map] at sim

theorem output_Conn_plan_open_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E}  (h : ∃ pm, x = setPath pm y) :
    output.Conn.plan_open iR iM eR eM x = output.Conn.plan_open iR iM eR eM y := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_plan_open_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_plan_open_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_plan_open_rd ?_)); exact ⟨_, rfl⟩))

end TcpLayerSentFrame
