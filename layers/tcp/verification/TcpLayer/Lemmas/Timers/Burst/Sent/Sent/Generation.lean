import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Fields
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.IdleSent
import TcpLayer.Effect.Output.Resent
import TcpLayer.Effect.Output.Sent

/-! # `output::Conn::sent` keeps the generation of its row, and whether it is released -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect

set_option autoImplicit false

namespace TcpLayerSentFrame

private def number {B E : Type} (row : conn.Conn B E) : U64 × Bool := (row.generation, row.orphaned)

theorem sent_keeps_number {B E : Type} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row next : conn.Conn B E} {built : output.Built} {now : U64}
    (run : output.Conn.sent iR iM eR eM row built now = ok next) :
    next.generation = row.generation ∧ next.orphaned = row.orphaned := by
  have again : ∀ {a b : conn.Conn B E} {start text prevMax : U64},
      output.Conn.resent iR iM eR eM a start text prevMax = ok b → number b = number a := by
    intro a b start text prevMax run
    cases (resent_effect iR iM eR eM a start text prevMax b).mp run <;> rfl
  have chilled : ∀ {a b : conn.Conn B E} {plan : output.Plan} {prevMax endSeq now : U64},
      output.Conn.sent_cold iR iM eR eM a plan prevMax endSeq now = ok b → number b = number a := by
    intro a b plan prevMax endSeq now run
    have same := congrArg number
      (TcpLayerTopTimersBurstSent.sent_cold_fields iR iM eR eM _ _ _ _ _ _ run).1
    exact same
  match (sent_effect iR iM eR eM row built now next).mp run with
  | .mk (self1 := s1) (self2 := s2) (self3 := s3) (self4 := s4) (self5 := s5) (self6 := s6) (self7 := s7)
      (resend_run := resend) (idle_run := idle) (end_run := ends) (karn_run := karn) (ack_run := ack)
      (retrans_run := retrans) (syn_fin_cold_run := cold) (tail_run := tail) .. =>
    have e1 : number s1 = number row := by
      cases resend with
      | no_resend _ | waits _ _ _ => rfl
      | resent_text _ _ run | resent_empty _ _ _ run => have same := again run; exact same
    have e2 : number s2 = number s1 := by
      cases idle with
      | off _ => rfl
      | on _ run => rw [idle_sent_eq] at run; obtain rfl := Library.ok_inj run; rfl
    have e3 : number s3 = number s2 := by
      cases ends with
      | plain _ _ | syn_only _ _ _ _ _ => rfl
      | with_fin _ _ _ _ _ run _ _ =>
        have same := congrArg number
          (TcpLayerTopTimersBurstSent.after_fin_sent_fields iR iM eR eM _ _ run).1
        exact same
    have e4 : number s4 = number s3 := by
      cases karn with
      | skip _ => rfl
      | karn _ run =>
        have same := congrArg number
          (TcpLayerTopTimersBurstSent.sent_karn_fields iR iM eR eM _ _ _ _ _ _ run)
        exact same
    have e5 : number s5 = number s4 := by
      cases ack with
      | no_ack _ => rfl
      | ack_syn _ _ run =>
        have same := congrArg number
          (TcpLayerTopTimersBurstSent.offered_syn_fields iR iM eR eM _ _ _ run)
        exact same
      | ack _ _ run =>
        have same := congrArg number
          (TcpLayerTopTimersBurstSent.offered_fields iR iM eR eM _ _ _ run)
        exact same
    have e6 : number s6 = number s5 := by
      cases retrans with
      | skip _ | empty _ _ _ | text_hot _ _ _ _ => rfl
      | text_cold _ _ _ _ run => have same := chilled run; exact same
    have e7 : number s7 = number s6 := by
      cases cold with
      | skip _ => rfl
      | cold _ _ _ run => have same := chilled run; exact same
    have e8 : number next = number s7 := by
      match tail with
      | .mk (self8 := s8) (self9 := s9) (moreText := more) _ _ armed settled _ =>
        have a8 : number s8 = number s7 := by
          cases armed with
          | off _ => rfl
          | on _ run => rw [arm_idle_eq] at run; obtain rfl := Library.ok_inj run; rfl
        have a9 : number s9 = number s8 := by cases settled <;> rfl
        unfold sentFinalRow
        split <;> exact a9.trans a8
    exact Prod.mk.inj (by rw [e8, e7, e6, e5, e4, e3, e2, e1] : number next = number row)

end TcpLayerSentFrame
