import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Sim
import FictionetLayerTcp.Groups.arrive_Conn_retransmission_allowed
import FictionetLayerTcp.Groups.output_Conn_sendable_unsent
import FictionetLayerTcp.Groups.output_Conn_stamp_held
import FictionetLayerTcp.Groups.output_Conn_ts_byte_room
import FictionetLayerTcp.Groups.output_Conn_window_field
import FictionetLayerTcp.Groups.tx_ip_fields
import FictionetLayerTcp.Groups.user_Conn_syn_unsent

/-! # Row readers `prepare` reaches, part 4

Each reads its row and never its path MSS (native `crates/layers/tcp/src`: none of
them reads `send_cold.path_mss`), so it answers the same on the row with the
path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem arrive_Conn_retransmission_allowed_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (flags : U8) (now : U64) :
    arrive.Conn.retransmission_allowed iR iM eR eM (setPath pm self) flags now =
      arrive.Conn.retransmission_allowed iR iM eR eM self flags now := rfl

theorem arrive_Conn_retransmission_allowed_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {flags : U8} {now : U64} (h : ∃ pm, x = setPath pm y) :
    arrive.Conn.retransmission_allowed iR iM eR eM x flags now = arrive.Conn.retransmission_allowed iR iM eR eM y flags now := by
  obtain ⟨pm, rfl⟩ := h
  exact arrive_Conn_retransmission_allowed_pf iR iM eR eM pm y flags now

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (arrive_Conn_retransmission_allowed_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_sendable_unsent_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (unsent : U64) (mss : U64) :
    output.Conn.sendable_unsent iR iM eR eM (setPath pm self) unsent mss =
      output.Conn.sendable_unsent iR iM eR eM self unsent mss := rfl

theorem output_Conn_sendable_unsent_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {unsent : U64} {mss : U64} (h : ∃ pm, x = setPath pm y) :
    output.Conn.sendable_unsent iR iM eR eM x unsent mss = output.Conn.sendable_unsent iR iM eR eM y unsent mss := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_sendable_unsent_pf iR iM eR eM pm y unsent mss

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_sendable_unsent_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_sendable_unsent_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_stamp_held_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (p : output.Plan) :
    output.Conn.stamp_held iR iM eR eM (setPath pm self) p =
      output.Conn.stamp_held iR iM eR eM self p := rfl

theorem output_Conn_stamp_held_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {p : output.Plan} (h : ∃ pm, x = setPath pm y) :
    output.Conn.stamp_held iR iM eR eM x p = output.Conn.stamp_held iR iM eR eM y p := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_stamp_held_pf iR iM eR eM pm y p

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_stamp_held_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_stamp_held_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_ts_byte_room_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    output.Conn.ts_byte_room iR iM eR eM (setPath pm self) =
      output.Conn.ts_byte_room iR iM eR eM self := rfl

theorem output_Conn_ts_byte_room_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E}  (h : ∃ pm, x = setPath pm y) :
    output.Conn.ts_byte_room iR iM eR eM x = output.Conn.ts_byte_room iR iM eR eM y := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_ts_byte_room_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_ts_byte_room_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_ts_byte_room_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_window_field_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (flags : U8) :
    output.Conn.window_field iR iM eR eM (setPath pm self) flags =
      output.Conn.window_field iR iM eR eM self flags := rfl

theorem output_Conn_window_field_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {flags : U8} (h : ∃ pm, x = setPath pm y) :
    output.Conn.window_field iR iM eR eM x flags = output.Conn.window_field iR iM eR eM y flags := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_window_field_pf iR iM eR eM pm y flags

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_window_field_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_window_field_rd ?_)); exact ⟨_, rfl⟩))

theorem tx_ip_fields_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (row : conn.Conn B E) (plan : output.Plan) :
    tx_ip_fields iR iM eR eM (setPath pm row) plan =
      tx_ip_fields iR iM eR eM row plan := rfl

theorem tx_ip_fields_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {plan : output.Plan} (h : ∃ pm, x = setPath pm y) :
    tx_ip_fields iR iM eR eM x plan = tx_ip_fields iR iM eR eM y plan := by
  obtain ⟨pm, rfl⟩ := h
  exact tx_ip_fields_pf iR iM eR eM pm y plan

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (tx_ip_fields_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (tx_ip_fields_rd ?_)); exact ⟨_, rfl⟩))

theorem user_Conn_syn_unsent_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    user.Conn.syn_unsent iR iM eR eM (setPath pm self) =
      user.Conn.syn_unsent iR iM eR eM self := rfl

theorem user_Conn_syn_unsent_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E}  (h : ∃ pm, x = setPath pm y) :
    user.Conn.syn_unsent iR iM eR eM x = user.Conn.syn_unsent iR iM eR eM y := by
  obtain ⟨pm, rfl⟩ := h
  exact user_Conn_syn_unsent_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (user_Conn_syn_unsent_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (user_Conn_syn_unsent_rd ?_)); exact ⟨_, rfl⟩))

end TcpLayerSentFrame
