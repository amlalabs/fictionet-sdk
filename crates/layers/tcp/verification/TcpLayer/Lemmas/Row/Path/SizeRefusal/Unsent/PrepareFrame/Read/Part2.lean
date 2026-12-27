import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Sim
import FictionetLayerTcp.Groups.output_Conn_data_mss
import FictionetLayerTcp.Groups.output_Conn_ep_repairing
import FictionetLayerTcp.Groups.output_Conn_fin_fits
import FictionetLayerTcp.Groups.output_Conn_fits
import FictionetLayerTcp.Groups.output_Conn_needs_full_header
import FictionetLayerTcp.Groups.output_Conn_plan_ack
import FictionetLayerTcp.Groups.output_Conn_plan_again
import FictionetLayerTcp.Groups.output_Conn_plan_limited_transmit
import FictionetLayerTcp.Groups.output_Conn_sack_blocks_cap
import FictionetLayerTcp.Groups.output_Planned
import FictionetLayerTcp.Groups.output_used_contains
import FictionetLayerTcp.Groups.output_Conn_plan_first
import FictionetLayerTcp.Groups.output_Conn_ep_holds_new
import FictionetLayerTcp.Groups.output_Conn_fin_goes
import FictionetLayerTcp.Groups.output_Conn_options
import FictionetLayerTcp.Groups.output_Conn_fill_sack_loop0

/-! # Row readers `prepare` reaches, part 2

Each reads its row and never its path MSS (native `crates/layers/tcp/src`: none of
them reads `send_cold.path_mss`), so it answers the same on the row with the
path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem output_Conn_ep_holds_new_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    output.Conn.ep_holds_new iR iM eR eM (setPath pm self) =
      output.Conn.ep_holds_new iR iM eR eM self := rfl

theorem output_Conn_ep_holds_new_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E}  (h : ∃ pm, x = setPath pm y) :
    output.Conn.ep_holds_new iR iM eR eM x = output.Conn.ep_holds_new iR iM eR eM y := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_ep_holds_new_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_ep_holds_new_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_ep_holds_new_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_ep_repairing_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    output.Conn.ep_repairing iR iM eR eM (setPath pm self) =
      output.Conn.ep_repairing iR iM eR eM self := rfl

theorem output_Conn_ep_repairing_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E}  (h : ∃ pm, x = setPath pm y) :
    output.Conn.ep_repairing iR iM eR eM x = output.Conn.ep_repairing iR iM eR eM y := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_ep_repairing_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_ep_repairing_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_ep_repairing_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_fill_sack_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (options : fictionet_proto_tcp.segment.Summary) (max_blocks : Usize) :
    output.Conn.fill_sack iR iM eR eM (setPath pm self) options max_blocks =
      output.Conn.fill_sack iR iM eR eM self options max_blocks := rfl

theorem output_Conn_fill_sack_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {options : fictionet_proto_tcp.segment.Summary} {max_blocks : Usize} (h : ∃ pm, x = setPath pm y) :
    output.Conn.fill_sack iR iM eR eM x options max_blocks = output.Conn.fill_sack iR iM eR eM y options max_blocks := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_fill_sack_pf iR iM eR eM pm y options max_blocks

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_fill_sack_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_fill_sack_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_fin_goes_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (text : U64) (unsent : U64) :
    output.Conn.fin_goes iR iM eR eM (setPath pm self) text unsent =
      output.Conn.fin_goes iR iM eR eM self text unsent := rfl

theorem output_Conn_fin_goes_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {text : U64} {unsent : U64} (h : ∃ pm, x = setPath pm y) :
    output.Conn.fin_goes iR iM eR eM x text unsent = output.Conn.fin_goes iR iM eR eM y text unsent := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_fin_goes_pf iR iM eR eM pm y text unsent

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_fin_goes_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_fin_goes_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_fits_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (unsent : U64) (mss : U64) :
    output.Conn.fits iR iM eR eM (setPath pm self) unsent mss =
      output.Conn.fits iR iM eR eM self unsent mss := rfl

theorem output_Conn_fits_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {unsent : U64} {mss : U64} (h : ∃ pm, x = setPath pm y) :
    output.Conn.fits iR iM eR eM x unsent mss = output.Conn.fits iR iM eR eM y unsent mss := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_fits_pf iR iM eR eM pm y unsent mss

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_fits_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_fits_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_needs_full_header_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (plan : output.Plan) :
    output.Conn.needs_full_header iR iM eR eM (setPath pm self) plan =
      output.Conn.needs_full_header iR iM eR eM self plan := rfl

theorem output_Conn_needs_full_header_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {plan : output.Plan} (h : ∃ pm, x = setPath pm y) :
    output.Conn.needs_full_header iR iM eR eM x plan = output.Conn.needs_full_header iR iM eR eM y plan := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_needs_full_header_pf iR iM eR eM pm y plan

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_needs_full_header_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_needs_full_header_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_options_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (flags : U8) (has_text : Bool) :
    output.Conn.options iR iM eR eM (setPath pm self) flags has_text =
      output.Conn.options iR iM eR eM self flags has_text := rfl

theorem output_Conn_options_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {flags : U8} {has_text : Bool} (h : ∃ pm, x = setPath pm y) :
    output.Conn.options iR iM eR eM x flags has_text = output.Conn.options iR iM eR eM y flags has_text := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_options_pf iR iM eR eM pm y flags has_text

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_options_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_options_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_plan_ack_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    output.Conn.plan_ack iR iM eR eM (setPath pm self) =
      output.Conn.plan_ack iR iM eR eM self := rfl

theorem output_Conn_plan_ack_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E}  (h : ∃ pm, x = setPath pm y) :
    output.Conn.plan_ack iR iM eR eM x = output.Conn.plan_ack iR iM eR eM y := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_plan_ack_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_plan_ack_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_plan_ack_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_plan_again_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (start : U64) (text : U64) :
    output.Conn.plan_again iR iM eR eM (setPath pm self) start text =
      output.Conn.plan_again iR iM eR eM self start text := rfl

theorem output_Conn_plan_again_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {start : U64} {text : U64} (h : ∃ pm, x = setPath pm y) :
    output.Conn.plan_again iR iM eR eM x start text = output.Conn.plan_again iR iM eR eM y start text := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_plan_again_pf iR iM eR eM pm y start text

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_plan_again_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_plan_again_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_plan_ecn_hold_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (unsent : U64) :
    output.Conn.plan_ecn_hold iR iM eR eM (setPath pm self) unsent =
      output.Conn.plan_ecn_hold iR iM eR eM self unsent := rfl

theorem output_Conn_plan_ecn_hold_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {unsent : U64} (h : ∃ pm, x = setPath pm y) :
    output.Conn.plan_ecn_hold iR iM eR eM x unsent = output.Conn.plan_ecn_hold iR iM eR eM y unsent := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_plan_ecn_hold_pf iR iM eR eM pm y unsent

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_plan_ecn_hold_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_plan_ecn_hold_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_plan_first_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    output.Conn.plan_first iR iM eR eM (setPath pm self) =
      output.Conn.plan_first iR iM eR eM self := rfl

theorem output_Conn_plan_first_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E}  (h : ∃ pm, x = setPath pm y) :
    output.Conn.plan_first iR iM eR eM x = output.Conn.plan_first iR iM eR eM y := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_plan_first_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_plan_first_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_plan_first_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_plan_limited_transmit_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (unsent : U64) :
    output.Conn.plan_limited_transmit iR iM eR eM (setPath pm self) unsent =
      output.Conn.plan_limited_transmit iR iM eR eM self unsent := rfl

theorem output_Conn_plan_limited_transmit_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {unsent : U64} (h : ∃ pm, x = setPath pm y) :
    output.Conn.plan_limited_transmit iR iM eR eM x unsent = output.Conn.plan_limited_transmit iR iM eR eM y unsent := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_plan_limited_transmit_pf iR iM eR eM pm y unsent

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_plan_limited_transmit_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_plan_limited_transmit_rd ?_)); exact ⟨_, rfl⟩))

end TcpLayerSentFrame
