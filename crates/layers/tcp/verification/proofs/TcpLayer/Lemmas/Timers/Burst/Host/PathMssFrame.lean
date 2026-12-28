import FictionetLayerTcp
import TcpLayer.Effect.Output.PlanPathRetry

/-! # The planner and the segment builder do not read the path MSS

`Conn::plan` and `Conn::build` (output.rs) read neither `send_cold.path_mss` nor anything
derived from it: the path MSS is read only by `send_mss_for` (arrive.rs) and the ICMP path
code (icmp.rs). A row that differs only in its path MSS plans and builds the same segment.

Most of the functions below are equal on the two rows by unfolding (`rfl`). `outgoing`
binds the row with the ACK number through a branch and is split on it first; `plan_open`
passes its callees the row with the resend mark it read and is rewritten callee by callee;
`plan_path_retry` goes through its reading (`TcpEffect.plan_path_retry_path_mss`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstHost

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem window_field_path_mss (c : conn.Conn B E) (p : U64) (flags : U8) :
    output.Conn.window_field iR iM eR eM { c with incarnation.send_cold.path_mss := p } flags =
      output.Conn.window_field iR iM eR eM c flags := by
  rfl

theorem needs_full_header_path_mss (c : conn.Conn B E) (p : U64) (plan : output.Plan) :
    output.Conn.needs_full_header iR iM eR eM { c with incarnation.send_cold.path_mss := p } plan =
      output.Conn.needs_full_header iR iM eR eM c plan := by
  rfl

theorem outgoing_path_mss (c : conn.Conn B E) (p : U64) (plan : output.Plan) (window : U16) :
    output.Conn.outgoing iR iM eR eM { c with incarnation.send_cold.path_mss := p } plan window =
      output.Conn.outgoing iR iM eR eM c plan window := by
  unfold output.Conn.outgoing
  by_cases ack : (plan.flags &&& arrive.ACK != 0#u8) = true
  · simp only [lift, ack, ↓reduceIte, bind_ok, bind_tc_ok, Std.bind_assoc, bind_assoc_eq, bind_tc_eq]
    rfl
  · simp only [lift, ack, Bool.false_eq_true, ↓reduceIte, bind_ok]
    rfl

theorem full_header_len_path_mss (c : conn.Conn B E) (p : U64) (plan : output.Plan)
    (window : U16) (text : Usize) :
    output.Conn.full_header_len iR iM eR eM { c with incarnation.send_cold.path_mss := p } plan
        window text =
      output.Conn.full_header_len iR iM eR eM c plan window text := by
  unfold output.Conn.full_header_len
  rw [outgoing_path_mss]

theorem build_path_mss (c : conn.Conn B E) (p : U64) (plan : output.Plan) :
    output.Conn.build iR iM eR eM { c with incarnation.send_cold.path_mss := p } plan =
      output.Conn.build iR iM eR eM c plan := by
  by_cases ack : (plan.flags &&& arrive.ACK != 0#u8) = true
  · simp only [output.Conn.build, output.Conn.full_header_len, output.Conn.outgoing, lift, ack,
      ↓reduceIte, bind_ok, bind_tc_ok, Std.bind_assoc, bind_assoc_eq, bind_tc_eq]
    rfl
  · simp only [output.Conn.build, output.Conn.full_header_len, output.Conn.outgoing, lift, ack,
      Bool.false_eq_true, ↓reduceIte, bind_ok, bind_tc_ok, Std.bind_assoc, bind_assoc_eq, bind_tc_eq]
    rfl

theorem plan_syn_path_mss (c : conn.Conn B E) (p : U64) (flags : U8) :
    output.Conn.plan_syn iR iM eR eM { c with incarnation.send_cold.path_mss := p } flags =
      output.Conn.plan_syn iR iM eR eM c flags := by
  rfl

theorem plan_syn_received_path_mss (c : conn.Conn B E) (p : U64) :
    output.Conn.plan_syn_received iR iM eR eM { c with incarnation.send_cold.path_mss := p } =
      output.Conn.plan_syn_received iR iM eR eM c := by
  rfl

theorem plan_ack_path_mss (c : conn.Conn B E) (p : U64) :
    output.Conn.plan_ack iR iM eR eM { c with incarnation.send_cold.path_mss := p } =
      output.Conn.plan_ack iR iM eR eM c := by
  rfl

/-! `plan_open` passes its callees the row with the resend mark it read. -/

theorem plan_ack_path_mss_resend (c : conn.Conn B E) (p : U64) (r : conn.Resend) :
    output.Conn.plan_ack iR iM eR eM
        { c with incarnation.send_cold.path_mss := p, incarnation.resend := r } =
      output.Conn.plan_ack iR iM eR eM { c with incarnation.resend := r } := by
  rfl

theorem plan_no_resend_path_mss_resend (c : conn.Conn B E) (p : U64) (r : conn.Resend) :
    output.Conn.plan_no_resend iR iM eR eM
        { c with incarnation.send_cold.path_mss := p, incarnation.resend := r } =
      output.Conn.plan_no_resend iR iM eR eM { c with incarnation.resend := r } := by
  rfl

theorem plan_owed_path_mss_resend (c : conn.Conn B E) (p : U64) (r : conn.Resend) :
    output.Conn.plan_owed iR iM eR eM
        { c with incarnation.send_cold.path_mss := p, incarnation.resend := r } =
      output.Conn.plan_owed iR iM eR eM { c with incarnation.resend := r } := by
  rfl

theorem stamp_held_path_mss_resend (c : conn.Conn B E) (p : U64) (r : conn.Resend)
    (plan : output.Plan) :
    output.Conn.stamp_held iR iM eR eM
        { c with incarnation.send_cold.path_mss := p, incarnation.resend := r } plan =
      output.Conn.stamp_held iR iM eR eM { c with incarnation.resend := r } plan := by
  rfl

theorem plan_path_retry_path_mss_resend (c : conn.Conn B E) (p : U64) (r : conn.Resend) :
    output.Conn.plan_path_retry iR iM eR eM
        { c with incarnation.send_cold.path_mss := p, incarnation.resend := r } =
      output.Conn.plan_path_retry iR iM eR eM { c with incarnation.resend := r } :=
  TcpEffect.plan_path_retry_path_mss iR iM eR eM { c with incarnation.resend := r } p

theorem plan_open_path_mss (c : conn.Conn B E) (p : U64) :
    output.Conn.plan_open iR iM eR eM { c with incarnation.send_cold.path_mss := p } =
      output.Conn.plan_open iR iM eR eM c := by
  unfold output.Conn.plan_open
  simp only [plan_syn_path_mss, plan_path_retry_path_mss_resend, plan_no_resend_path_mss_resend,
    plan_owed_path_mss_resend, stamp_held_path_mss_resend, plan_ack_path_mss_resend]

theorem plan_path_mss (c : conn.Conn B E) (p : U64) :
    output.Conn.plan iR iM eR eM { c with incarnation.send_cold.path_mss := p } =
      output.Conn.plan iR iM eR eM c := by
  unfold output.Conn.plan
  simp only [plan_open_path_mss, plan_syn_path_mss, plan_syn_received_path_mss, plan_ack_path_mss]

/-- The prepared plan's readiness is independent of the stored resolution token. -/
theorem build_resolution_fields (c : conn.Conn B E) (token : U128)
    (soft : Option fictionet_interface_datagrams.IcmpMessage) (changed : Bool) (reports : conn.Reports) (plan : output.Plan) :
    output.Conn.build iR iM eR eM { c with incarnation.wait_v6 := token, incarnation.soft_error := soft, changed, reports } plan =
      output.Conn.build iR iM eR eM c plan := by
  by_cases ack : (plan.flags &&& arrive.ACK != 0#u8) = true
  · simp only [output.Conn.build, output.Conn.full_header_len, output.Conn.outgoing, lift, ack,
      ↓reduceIte, bind_ok, bind_tc_ok, Std.bind_assoc, bind_assoc_eq, bind_tc_eq]
    rfl
  · simp only [output.Conn.build, output.Conn.full_header_len, output.Conn.outgoing, lift, ack,
      Bool.false_eq_true, ↓reduceIte, bind_ok, bind_tc_ok, Std.bind_assoc, bind_assoc_eq, bind_tc_eq]
    rfl

theorem plan_resolution_fields (c : conn.Conn B E) (token : U128)
    (soft : Option fictionet_interface_datagrams.IcmpMessage) (changed : Bool) (reports : conn.Reports) :
    output.Conn.plan iR iM eR eM { c with incarnation.wait_v6 := token, incarnation.soft_error := soft, changed, reports } =
      output.Conn.plan iR iM eR eM c := by
  rfl

end TcpLayerTopTimersBurstHost
