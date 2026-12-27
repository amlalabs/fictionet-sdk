import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Sim
import FictionetLayerTcp.Groups.arrive_Conn_returns_to_listen
import FictionetLayerTcp.Groups.conn_Conn_receive_window
import FictionetLayerTcp.Groups.conn_Conn_syn_timestamp_offer
import FictionetLayerTcp.Groups.conn_Conn_time_wait_due
import FictionetLayerTcp.Groups.conn_Conn_tx_tos
import FictionetLayerTcp.Groups.conn_Conn_window_offered_near_limit
import FictionetLayerTcp.Groups.output_Conn_data_mss
import FictionetLayerTcp.Groups.output_Conn_data_mss_cold
import FictionetLayerTcp.Groups.ring_Ring_capacity
import FictionetLayerTcp.Groups.ring_Ring_room
import FictionetLayerTcp.Groups.seq_wire
import FictionetLayerTcp.Groups.conn_Conn_update_step
import FictionetLayerTcp.Groups.conn_Conn_window_offered
import FictionetLayerTcp.Groups.conn_Conn_room
import FictionetLayerTcp.Groups.conn_Conn_tx_tsval

/-! # Row readers `prepare` reaches, part 1

Each reads its row and never its path MSS (native `crates/layers/tcp/src`: none of
them reads `send_cold.path_mss`), so it answers the same on the row with the
path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem arrive_Conn_returns_to_listen_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    arrive.Conn.returns_to_listen iR iM eR eM (setPath pm self) =
      arrive.Conn.returns_to_listen iR iM eR eM self := rfl

theorem arrive_Conn_returns_to_listen_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E}  (h : ∃ pm, x = setPath pm y) :
    arrive.Conn.returns_to_listen iR iM eR eM x = arrive.Conn.returns_to_listen iR iM eR eM y := by
  obtain ⟨pm, rfl⟩ := h
  exact arrive_Conn_returns_to_listen_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (arrive_Conn_returns_to_listen_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (arrive_Conn_returns_to_listen_rd ?_)); exact ⟨_, rfl⟩))

theorem conn_Conn_receive_window_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    conn.Conn.receive_window iR iM eR eM (setPath pm self) =
      conn.Conn.receive_window iR iM eR eM self := rfl

theorem conn_Conn_receive_window_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E}  (h : ∃ pm, x = setPath pm y) :
    conn.Conn.receive_window iR iM eR eM x = conn.Conn.receive_window iR iM eR eM y := by
  obtain ⟨pm, rfl⟩ := h
  exact conn_Conn_receive_window_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (conn_Conn_receive_window_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (conn_Conn_receive_window_rd ?_)); exact ⟨_, rfl⟩))

theorem conn_Conn_room_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    conn.Conn.room iR iM eR eM (setPath pm self) =
      conn.Conn.room iR iM eR eM self := rfl

theorem conn_Conn_room_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E}  (h : ∃ pm, x = setPath pm y) :
    conn.Conn.room iR iM eR eM x = conn.Conn.room iR iM eR eM y := by
  obtain ⟨pm, rfl⟩ := h
  exact conn_Conn_room_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (conn_Conn_room_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (conn_Conn_room_rd ?_)); exact ⟨_, rfl⟩))

theorem conn_Conn_syn_timestamp_offer_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    conn.Conn.syn_timestamp_offer iR iM eR eM (setPath pm self) =
      conn.Conn.syn_timestamp_offer iR iM eR eM self := rfl

theorem conn_Conn_syn_timestamp_offer_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E}  (h : ∃ pm, x = setPath pm y) :
    conn.Conn.syn_timestamp_offer iR iM eR eM x = conn.Conn.syn_timestamp_offer iR iM eR eM y := by
  obtain ⟨pm, rfl⟩ := h
  exact conn_Conn_syn_timestamp_offer_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (conn_Conn_syn_timestamp_offer_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (conn_Conn_syn_timestamp_offer_rd ?_)); exact ⟨_, rfl⟩))

theorem conn_Conn_time_wait_due_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (now : U64) :
    conn.Conn.time_wait_due iR iM eR eM (setPath pm self) now =
      conn.Conn.time_wait_due iR iM eR eM self now := rfl

theorem conn_Conn_time_wait_due_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {now : U64} (h : ∃ pm, x = setPath pm y) :
    conn.Conn.time_wait_due iR iM eR eM x now = conn.Conn.time_wait_due iR iM eR eM y now := by
  obtain ⟨pm, rfl⟩ := h
  exact conn_Conn_time_wait_due_pf iR iM eR eM pm y now

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (conn_Conn_time_wait_due_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (conn_Conn_time_wait_due_rd ?_)); exact ⟨_, rfl⟩))

theorem conn_Conn_tx_tos_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (seq : U64) (text : U64) (flags : U8) :
    conn.Conn.tx_tos iR iM eR eM (setPath pm self) seq text flags =
      conn.Conn.tx_tos iR iM eR eM self seq text flags := rfl

theorem conn_Conn_tx_tos_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {seq : U64} {text : U64} {flags : U8} (h : ∃ pm, x = setPath pm y) :
    conn.Conn.tx_tos iR iM eR eM x seq text flags = conn.Conn.tx_tos iR iM eR eM y seq text flags := by
  obtain ⟨pm, rfl⟩ := h
  exact conn_Conn_tx_tos_pf iR iM eR eM pm y seq text flags

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (conn_Conn_tx_tos_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (conn_Conn_tx_tos_rd ?_)); exact ⟨_, rfl⟩))

theorem conn_Conn_tx_tsval_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    conn.Conn.tx_tsval iR iM eR eM (setPath pm self) =
      conn.Conn.tx_tsval iR iM eR eM self := rfl

theorem conn_Conn_tx_tsval_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E}  (h : ∃ pm, x = setPath pm y) :
    conn.Conn.tx_tsval iR iM eR eM x = conn.Conn.tx_tsval iR iM eR eM y := by
  obtain ⟨pm, rfl⟩ := h
  exact conn_Conn_tx_tsval_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (conn_Conn_tx_tsval_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (conn_Conn_tx_tsval_rd ?_)); exact ⟨_, rfl⟩))

theorem conn_Conn_update_step_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    conn.Conn.update_step iR iM eR eM (setPath pm self) =
      conn.Conn.update_step iR iM eR eM self := rfl

theorem conn_Conn_update_step_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E}  (h : ∃ pm, x = setPath pm y) :
    conn.Conn.update_step iR iM eR eM x = conn.Conn.update_step iR iM eR eM y := by
  obtain ⟨pm, rfl⟩ := h
  exact conn_Conn_update_step_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (conn_Conn_update_step_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (conn_Conn_update_step_rd ?_)); exact ⟨_, rfl⟩))

theorem conn_Conn_window_offered_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    conn.Conn.window_offered iR iM eR eM (setPath pm self) =
      conn.Conn.window_offered iR iM eR eM self := rfl

theorem conn_Conn_window_offered_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E}  (h : ∃ pm, x = setPath pm y) :
    conn.Conn.window_offered iR iM eR eM x = conn.Conn.window_offered iR iM eR eM y := by
  obtain ⟨pm, rfl⟩ := h
  exact conn_Conn_window_offered_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (conn_Conn_window_offered_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (conn_Conn_window_offered_rd ?_)); exact ⟨_, rfl⟩))

theorem conn_Conn_window_offered_near_limit_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E) (room : U64) :
    conn.Conn.window_offered_near_limit iR iM eR eM (setPath pm self) room =
      conn.Conn.window_offered_near_limit iR iM eR eM self room := rfl

theorem conn_Conn_window_offered_near_limit_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E} {room : U64} (h : ∃ pm, x = setPath pm y) :
    conn.Conn.window_offered_near_limit iR iM eR eM x room = conn.Conn.window_offered_near_limit iR iM eR eM y room := by
  obtain ⟨pm, rfl⟩ := h
  exact conn_Conn_window_offered_near_limit_pf iR iM eR eM pm y room

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (conn_Conn_window_offered_near_limit_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (conn_Conn_window_offered_near_limit_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_data_mss_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    output.Conn.data_mss iR iM eR eM (setPath pm self) =
      output.Conn.data_mss iR iM eR eM self := rfl

theorem output_Conn_data_mss_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E}  (h : ∃ pm, x = setPath pm y) :
    output.Conn.data_mss iR iM eR eM x = output.Conn.data_mss iR iM eR eM y := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_data_mss_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_data_mss_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_data_mss_rd ?_)); exact ⟨_, rfl⟩))

theorem output_Conn_data_mss_cold_pf {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (self : conn.Conn B E)  :
    output.Conn.data_mss_cold iR iM eR eM (setPath pm self) =
      output.Conn.data_mss_cold iR iM eR eM self := rfl

theorem output_Conn_data_mss_cold_rd {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {x y : conn.Conn B E}  (h : ∃ pm, x = setPath pm y) :
    output.Conn.data_mss_cold iR iM eR eM x = output.Conn.data_mss_cold iR iM eR eM y := by
  obtain ⟨pm, rfl⟩ := h
  exact output_Conn_data_mss_cold_pf iR iM eR eM pm y 

macro_rules
  | `(tactic| path_read) => `(tactic| ((with_reducible refine bind_eq (output_Conn_data_mss_cold_rd ?_) (fun _ => ?_)); exact ⟨_, rfl⟩))

macro_rules
  | `(tactic| path_call) => `(tactic| ((with_reducible refine same_sim (output_Conn_data_mss_cold_rd ?_)); exact ⟨_, rfl⟩))

end TcpLayerSentFrame
