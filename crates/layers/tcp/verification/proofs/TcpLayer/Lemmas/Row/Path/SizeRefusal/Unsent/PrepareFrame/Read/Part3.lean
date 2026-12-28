import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Sim
import FictionetLayerTcp.Groups.output_Conn_data_mss
import FictionetLayerTcp.Groups.output_Conn_fits
import FictionetLayerTcp.Groups.output_Conn_plan_limited_transmit
import FictionetLayerTcp.Groups.output_Conn_plan_syn
import FictionetLayerTcp.Groups.output_Conn_sack_blocks_cap
import FictionetLayerTcp.Groups.output_Conn_initial_segments_sent
import FictionetLayerTcp.Groups.output_segment_or_nothing
import FictionetLayerTcp.Groups.output_Conn_plan_lost
import FictionetLayerTcp.Groups.output_Conn_plan_owed
import FictionetLayerTcp.Groups.output_Conn_plan_resend
import FictionetLayerTcp.Groups.output_Conn_plan_new_initial
import FictionetLayerTcp.Groups.output_Conn_plan_new_text
import FictionetLayerTcp.Groups.output_Conn_plan_new_tx
import FictionetLayerTcp.Groups.output_Conn_plan_new_cold
import FictionetLayerTcp.Groups.output_Conn_plan_syn_received
import FictionetLayerTcp.Groups.output_Conn_sendable_counted
import FictionetLayerTcp.Groups.output_Conn_plan_no_resend

/-! # Row readers `prepare` reaches, part 3

Each reads its row and never its path MSS (native `crates/layers/tcp/src`: none of
them reads `send_cold.path_mss`), so it answers the same on the row with the
path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem output_Conn_plan_lost_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    output.Conn.plan_lost iR iM eR eM (setPath pm self) =
      output.Conn.plan_lost iR iM eR eM self := rfl

theorem output_Conn_plan_lost_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E}  (h : ∃ pm, x = setPath pm y) :
    output.Conn.plan_lost iR iM eR eM x = output.Conn.plan_lost iR iM eR eM y := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_plan_lost_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_plan_lost_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_plan_lost_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_plan_new_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    output.Conn.plan_no_resend iR iM eR eM (setPath pm self) =
      output.Conn.plan_no_resend iR iM eR eM self := rfl

theorem output_Conn_plan_new_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E}  (h : ∃ pm, x = setPath pm y) :
    output.Conn.plan_no_resend iR iM eR eM x = output.Conn.plan_no_resend iR iM eR eM y := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_plan_new_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_plan_new_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_plan_new_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_plan_new_cold_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (unsent : U64) :
    output.Conn.plan_new_cold iR iM eR eM (setPath pm self) unsent =
      output.Conn.plan_new_cold iR iM eR eM self unsent := rfl

theorem output_Conn_plan_new_cold_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {unsent : U64} (h : ∃ pm, x = setPath pm y) :
    output.Conn.plan_new_cold iR iM eR eM x unsent = output.Conn.plan_new_cold iR iM eR eM y unsent := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_plan_new_cold_pf iR iM eR eM pm y unsent

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_plan_new_cold_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_plan_new_cold_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_plan_new_initial_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (unsent : U64) :
    output.Conn.plan_new_initial iR iM eR eM (setPath pm self) unsent =
      output.Conn.plan_new_initial iR iM eR eM self unsent := rfl

theorem output_Conn_plan_new_initial_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {unsent : U64} (h : ∃ pm, x = setPath pm y) :
    output.Conn.plan_new_initial iR iM eR eM x unsent = output.Conn.plan_new_initial iR iM eR eM y unsent := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_plan_new_initial_pf iR iM eR eM pm y unsent

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_plan_new_initial_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_plan_new_initial_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_plan_new_text_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (unsent : U64) (text : U64) :
    output.Conn.plan_new_text iR iM eR eM (setPath pm self) unsent text =
      output.Conn.plan_new_text iR iM eR eM self unsent text := rfl

theorem output_Conn_plan_new_text_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {unsent : U64} {text : U64} (h : ∃ pm, x = setPath pm y) :
    output.Conn.plan_new_text iR iM eR eM x unsent text = output.Conn.plan_new_text iR iM eR eM y unsent text := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_plan_new_text_pf iR iM eR eM pm y unsent text

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_plan_new_text_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_plan_new_text_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_plan_new_tx_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (unsent : U64) (counted : Bool) :
    output.Conn.plan_new_tx iR iM eR eM (setPath pm self) unsent counted =
      output.Conn.plan_new_tx iR iM eR eM self unsent counted := rfl

theorem output_Conn_plan_new_tx_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {unsent : U64} {counted : Bool} (h : ∃ pm, x = setPath pm y) :
    output.Conn.plan_new_tx iR iM eR eM x unsent counted = output.Conn.plan_new_tx iR iM eR eM y unsent counted := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_plan_new_tx_pf iR iM eR eM pm y unsent counted

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_plan_new_tx_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_plan_new_tx_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_plan_owed_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    output.Conn.plan_owed iR iM eR eM (setPath pm self) =
      output.Conn.plan_owed iR iM eR eM self := rfl

theorem output_Conn_plan_owed_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E}  (h : ∃ pm, x = setPath pm y) :
    output.Conn.plan_owed iR iM eR eM x = output.Conn.plan_owed iR iM eR eM y := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_plan_owed_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_plan_owed_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_plan_owed_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_plan_resend_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    output.Conn.plan_resend iR iM eR eM (setPath pm self) =
      output.Conn.plan_resend iR iM eR eM self := rfl

theorem output_Conn_plan_resend_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E}  (h : ∃ pm, x = setPath pm y) :
    output.Conn.plan_resend iR iM eR eM x = output.Conn.plan_resend iR iM eR eM y := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_plan_resend_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_plan_resend_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_plan_resend_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_plan_syn_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (flags : U8) :
    output.Conn.plan_syn iR iM eR eM (setPath pm self) flags =
      output.Conn.plan_syn iR iM eR eM self flags := rfl

theorem output_Conn_plan_syn_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {flags : U8} (h : ∃ pm, x = setPath pm y) :
    output.Conn.plan_syn iR iM eR eM x flags = output.Conn.plan_syn iR iM eR eM y flags := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_plan_syn_pf iR iM eR eM pm y flags

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_plan_syn_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_plan_syn_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_plan_syn_received_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    output.Conn.plan_syn_received iR iM eR eM (setPath pm self) =
      output.Conn.plan_syn_received iR iM eR eM self := rfl

theorem output_Conn_plan_syn_received_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E}  (h : ∃ pm, x = setPath pm y) :
    output.Conn.plan_syn_received iR iM eR eM x = output.Conn.plan_syn_received iR iM eR eM y := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_plan_syn_received_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_plan_syn_received_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_plan_syn_received_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_sack_blocks_cap_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (has_text : Bool) :
    output.Conn.sack_blocks_cap iR iM eR eM (setPath pm self) has_text =
      output.Conn.sack_blocks_cap iR iM eR eM self has_text := rfl

theorem output_Conn_sack_blocks_cap_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {has_text : Bool} (h : ∃ pm, x = setPath pm y) :
    output.Conn.sack_blocks_cap iR iM eR eM x has_text = output.Conn.sack_blocks_cap iR iM eR eM y has_text := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_sack_blocks_cap_pf iR iM eR eM pm y has_text

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_sack_blocks_cap_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_sack_blocks_cap_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_sendable_counted_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (unsent : U64) (mss : U64) :
    output.Conn.sendable_counted iR iM eR eM (setPath pm self) unsent mss =
      output.Conn.sendable_counted iR iM eR eM self unsent mss := rfl

theorem output_Conn_sendable_counted_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {unsent : U64} {mss : U64} (h : ∃ pm, x = setPath pm y) :
    output.Conn.sendable_counted iR iM eR eM x unsent mss = output.Conn.sendable_counted iR iM eR eM y unsent mss := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_sendable_counted_pf iR iM eR eM pm y unsent mss

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_sendable_counted_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_sendable_counted_rd ?_)); exact ⟨_, rfl⟩))

end TcpLayerSentFrame
