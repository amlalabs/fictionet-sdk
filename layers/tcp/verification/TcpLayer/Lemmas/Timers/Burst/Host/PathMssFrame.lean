import FictionetLayerTcp
import TcpLayer.Effect.Output.PlanPathRetry

/-! # The planner and the segment builder do not read the path MSS

`Conn::plan` and `Conn::build` (output.rs) read neither `send_cold.path_mss` nor anything
derived from it: the path MSS is read only by `send_mss_for` (arrive.rs) and the ICMP path
code (icmp.rs). A row that differs only in its path MSS plans and builds the same segment.

Most of the functions below are equal on the two rows by unfolding (`rfl`). The ones that
bind a part of the row through a branch (`outgoing` binds the row with the ACK number,
`plan_open` binds the resend mark) are split on that branch first, and `plan_path_retry`
goes through its reading (`TcpEffect.plan_path_retry_path_mss`). -/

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

theorem plan_open_path_mss (c : conn.Conn B E) (p : U64) :
    output.Conn.plan_open iR iM eR eM { c with incarnation.send_cold.path_mss := p } =
      output.Conn.plan_open iR iM eR eM c := by
  unfold output.Conn.plan_open
  cases resend : c.incarnation.resend
  all_goals
    dsimp only
    simp only [resend, lift, bind_ok, bind_tc_ok, ↓reduceIte, Bool.false_eq_true]
  · have retry : output.Conn.plan_path_retry iR iM eR eM
        { c with incarnation.send_cold.path_mss := p, incarnation.resend := .No } =
        output.Conn.plan_path_retry iR iM eR eM { c with incarnation.resend := .No } :=
      TcpEffect.plan_path_retry_path_mss iR iM eR eM { c with incarnation.resend := .No } p
    dsimp only at retry
    rw [retry]
    rfl
  all_goals rfl

theorem plan_path_mss (c : conn.Conn B E) (p : U64) :
    output.Conn.plan iR iM eR eM { c with incarnation.send_cold.path_mss := p } =
      output.Conn.plan iR iM eR eM c := by
  unfold output.Conn.plan
  simp only [plan_open_path_mss]
  rfl

end TcpLayerTopTimersBurstHost
