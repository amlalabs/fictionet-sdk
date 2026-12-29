module

public import FictionetLayerTcp.Groups.output_Conn_data_mss
public import Library
public import TcpLayer.Effect.Output.DataMss
public import FictionetLayerTcp.Groups.output_Conn_plan_first
public import FictionetLayerTcp.Groups.output_Conn_plan_lost
public import FictionetLayerTcp.Groups.output_Conn_plan_resend
import all FictionetLayerTcp.Groups.arrive_ACK
import all FictionetLayerTcp.Groups.arrive_FIN
import all FictionetLayerTcp.Groups.arrive_PSH
import all FictionetLayerTcp.Groups.assemble_Runs_first_hole
import all FictionetLayerTcp.Groups.assemble_Runs_lost_edge
import all FictionetLayerTcp.Groups.assemble_first_hole_loop
import all FictionetLayerTcp.Groups.assemble_lost_edge_loop
import all FictionetLayerTcp.Groups.conn_COLD_TX
import all FictionetLayerTcp.Groups.conn_Conn_unsent
import all FictionetLayerTcp.Groups.output_Conn_data_mss
import all FictionetLayerTcp.Groups.output_Conn_data_mss_cold
import all FictionetLayerTcp.Groups.output_Conn_fin_fits
import all FictionetLayerTcp.Groups.output_Conn_plan_again
import all FictionetLayerTcp.Groups.output_Conn_plan_first
import all FictionetLayerTcp.Groups.output_Conn_plan_lost
import all FictionetLayerTcp.Groups.output_Conn_plan_resend
import all FictionetLayerTcp.Groups.output_Conn_sack_blocks_cap
import all FictionetLayerTcp.Groups.seq_max64
import all FictionetLayerTcp.Groups.seq_min64
import all FictionetLayerTcp.Groups.seq_sub0

@[expose] public section

/-! # `Conn::plan_resend`, the one place proofs read it

`plan_resend` selects the retransmission planner from `resend`: `plan_lost`
when `resend` is `.Lost`, and `plan_first` otherwise (`.No` or `.First`).

`plan_resend_effect` states both outcomes as `PlanResendRun`. This is the only
file that unfolds `output.Conn.plan_resend`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `plan_resend` answers. -/
inductive PlanResendRun (self : conn.Conn B E) : Option output.Plan → Prop
  /-- `resend = .Lost`: delegate to `plan_lost`. -/
  | lost {o : Option output.Plan}
      (is_lost : self.incarnation.resend = .Lost)
      (lost_ok : output.Conn.plan_lost iR iM eR eM self = ok o) :
      PlanResendRun self o
  /-- `resend ≠ .Lost`: delegate to `plan_first`. -/
  | first {o : Option output.Plan}
      (not_lost : self.incarnation.resend ≠ .Lost)
      (first_ok : output.Conn.plan_first iR iM eR eM self = ok o) :
      PlanResendRun self o

/-- `PlanResendRun` is deterministic. -/
theorem PlanResendRun.det {self : conn.Conn B E} {r1 r2 : Option output.Plan}
    (h1 : PlanResendRun iR iM eR eM self r1)
    (h2 : PlanResendRun iR iM eR eM self r2) : r1 = r2 := by
  match h1, h2 with
  | .lost (lost_ok := ho1) .., .lost (lost_ok := ho2) .. =>
    rw [ho1, Result.ok.injEq] at ho2
    exact ho2
  | .lost (is_lost := hl) .., .first (not_lost := hnl) ..
  | .first (not_lost := hnl) .., .lost (is_lost := hl) .. =>
    exact absurd hl hnl
  | .first (first_ok := hf1) .., .first (first_ok := hf2) .. =>
    rw [hf1, Result.ok.injEq] at hf2
    exact hf2

theorem plan_resend_to_run {self : conn.Conn B E} {o : Option output.Plan}
    (h : output.Conn.plan_resend iR iM eR eM self = ok o) :
    PlanResendRun iR iM eR eM self o := by
  unfold output.Conn.plan_resend at h
  cases hr : self.incarnation.resend
  · rw [hr] at h
    simp only [bind_ok] at h
    exact .first (by rw [hr]; intro e; cases e) h
  · rw [hr] at h
    simp only [bind_ok] at h
    exact .first (by rw [hr]; intro e; cases e) h
  · rw [hr] at h
    simp only [bind_ok] at h
    exact .lost hr h

theorem plan_resend_of_run {self : conn.Conn B E} {o : Option output.Plan}
    (run : PlanResendRun iR iM eR eM self o) :
    output.Conn.plan_resend iR iM eR eM self = ok o := by
  unfold output.Conn.plan_resend
  match run with
  | .lost (is_lost := hl) (lost_ok := hok) =>
    rw [hl]
    simp only [bind_ok]
    exact hok
  | .first (not_lost := hnl) (first_ok := hok) =>
    cases hr : self.incarnation.resend
    · simp only [bind_ok]
      exact hok
    · simp only [bind_ok]
      exact hok
    · exact absurd hr hnl

/-- Equation of `plan_resend`: `.Lost` runs `plan_lost`; otherwise `plan_first`. -/
theorem plan_resend_eq (self : conn.Conn B E) :
    output.Conn.plan_resend iR iM eR eM self =
      match self.incarnation.resend with
      | .Lost => output.Conn.plan_lost iR iM eR eM self
      | _ => output.Conn.plan_first iR iM eR eM self := by
  have eta : ∀ r, self.incarnation.resend = r →
      ({ self with incarnation := { self.incarnation with resend := r } } : conn.Conn B E) = self := by
    intro r hr; subst hr; rfl
  unfold output.Conn.plan_resend
  cases hr : self.incarnation.resend
  · simp only [bind_ok]
    exact congrArg (output.Conn.plan_first iR iM eR eM) (eta _ hr)
  · simp only [bind_ok]
    exact congrArg (output.Conn.plan_first iR iM eR eM) (eta _ hr)
  · simp only [bind_ok]
    exact congrArg (output.Conn.plan_lost iR iM eR eM) (eta _ hr)

/-- The effect lemma of `plan_resend`, the only proof that unfolds it. -/
theorem plan_resend_effect (self : conn.Conn B E) (o : Option output.Plan) :
    output.Conn.plan_resend iR iM eR eM self = ok o ↔ PlanResendRun iR iM eR eM self o :=
  ⟨plan_resend_to_run iR iM eR eM, plan_resend_of_run iR iM eR eM⟩

/-- It reads no timer, and of the marks only `COLD_TX`. -/
theorem plan_resend_timers {row other : conn.Conn B E}
    (tx : other.incarnation.cold_mask &&& conn.COLD_TX = row.incarnation.cold_mask &&& conn.COLD_TX) :
    output.Conn.plan_resend iR iM eR eM (withTimersOf row other) = output.Conn.plan_resend iR iM eR eM row := by
  unfold output.Conn.plan_resend output.Conn.plan_first output.Conn.plan_lost
  simp only [data_mss_timers iR iM eR eM tx]
  rfl

end TcpEffect
