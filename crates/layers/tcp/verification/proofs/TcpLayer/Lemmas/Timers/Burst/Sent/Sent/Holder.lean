import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Fields
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.NextSent
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.IdleSent
import TcpLayer.Effect.Conn.SendShut
import TcpLayer.Effect.Output.Resent
import TcpLayer.Effect.Output.Sent

/-! # What `output::Conn::sent` keeps of its row

Its generation, whether it is released, both its buffers and its numbering. Its state stays, or goes on to the state after our
FIN; the right edge of its receive window goes at most forward. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect

set_option autoImplicit false

namespace TcpLayerSentFrame

/-- What `sent` keeps of a row, the state and the receive side. -/
private abbrev holderOf {B E : Type} (row : conn.Conn B E) :
    (U64 × Bool × ring.Ring B × ring.Ring B × conn.Reset × Numbering) × conn.State × Received :=
  ((row.generation, row.orphaned, row.send_buffer, row.recv_buffer, row.reset, numbering row), row.incarnation.state, received row)

theorem sent_keeps_holder {B E : Type} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row next : conn.Conn B E} {built : output.Built} {now : U64}
    (run : output.Conn.sent iR iM eR eM row built now = ok next) :
    (next.generation, next.orphaned, next.send_buffer, next.recv_buffer, next.reset, numbering next) =
        (row.generation, row.orphaned, row.send_buffer, row.recv_buffer, row.reset, numbering row) ∧
      (next.incarnation.state = row.incarnation.state ∨
        (row.incarnation.state = .SynReceived ∧ next.incarnation.state = .FinWait1) ∨
        (row.incarnation.state = .Established ∧ next.incarnation.state = .FinWait1) ∨
        (row.incarnation.state = .CloseWait ∧ next.incarnation.state = .LastAck)) ∧
      received row ≤ received next := by
  have again : ∀ {a b : conn.Conn B E} {start text prevMax : U64},
      output.Conn.resent iR iM eR eM a start text prevMax = ok b → holderOf b = holderOf a := by
    intro a b start text prevMax run
    cases (resent_effect iR iM eR eM a start text prevMax b).mp run <;> rfl
  have chilled : ∀ {a b : conn.Conn B E} {plan : output.Plan} {prevMax endSeq now : U64},
      output.Conn.sent_cold iR iM eR eM a plan prevMax endSeq now = ok b → holderOf b = holderOf a := by
    intro a b plan prevMax endSeq now run
    have same := congrArg holderOf
      (TcpLayerTopTimersBurstSent.sent_cold_fields iR iM eR eM _ _ _ _ _ _ run).1
    exact same
  match (sent_effect iR iM eR eM row built now next).mp run with
  | .mk (timerChanged2 := changed) (self1 := s1) (self2 := s2) (self3 := s3) (self4 := s4) (self5 := s5) (self6 := s6) (self7 := s7)
      (resend_run := resend) (idle_run := idle) (end_run := ends) (karn_run := karn) (skip_run := skip) (ack_run := ack)
      (retrans_run := retrans) (syn_fin_cold_run := cold) (tail_run := tail) .. =>
    have e1 : holderOf s1 = holderOf row := by
      cases resend with
      | no_resend _ | waits _ _ _ => rfl
      | resent_text _ _ run | resent_empty _ _ _ run => have same := again run; exact same
    have e2 : holderOf s2 = holderOf s1 := by
      cases idle with
      | off _ => rfl
      | on _ run => rw [idle_sent_eq] at run; obtain rfl := Library.ok_inj run; rfl
    have e3 : (holderOf s3).1 = (holderOf s2).1 ∧
        (s3.incarnation.state = s2.incarnation.state ∨
          (s2.incarnation.state = .SynReceived ∧ s3.incarnation.state = .FinWait1) ∨
          (s2.incarnation.state = .Established ∧ s3.incarnation.state = .FinWait1) ∨
          (s2.incarnation.state = .CloseWait ∧ s3.incarnation.state = .LastAck)) ∧
        received s3 = received s2 := by
      cases ends with
      | plain _ _ | syn_only _ _ _ _ _ => exact ⟨rfl, .inl rfl, rfl⟩
      | with_fin _ _ _ _ _ run _ _ =>
        obtain ⟨same, step, -⟩ := TcpLayerTopTimersBurstSent.after_fin_sent_fields iR iM eR eM _ _ run
        have kept := congrArg (fun row => (holderOf row).1) same
        have still := congrArg received same
        exact ⟨kept, step, still⟩
    have e4 : holderOf s4 = holderOf s3 := by
      cases karn with
      | skip _ => rfl
      | karn _ run =>
        have same := congrArg holderOf
          (TcpLayerTopTimersBurstSent.sent_karn_fields iR iM eR eM _ _ _ _ _ _ run)
        exact same
    obtain ⟨_, rfl, -⟩ := TcpLayerTopTimersBurstSent.sent_skip_next skip
    have e5 : (holderOf s5).1 = (holderOf s4).1 ∧ s5.incarnation.state = s4.incarnation.state ∧
        received s4 ≤ received s5 := by
      cases ack with
      | no_ack _ => exact ⟨rfl, rfl, le_refl _⟩
      | ack_syn _ _ run =>
        cases (offered_syn_effect iR iM eR eM _ _ _).mp run with
        | offered _ wider => exact ⟨rfl, rfl, received_widened wider⟩
      | ack _ _ run =>
        cases (offered_effect iR iM eR eM _ _ _).mp run with
        | offered _ _ wider => exact ⟨rfl, rfl, received_widened wider⟩
    have e6 : holderOf s6 = holderOf s5 := by
      cases retrans with
      | skip _ | empty _ _ _ | text_hot _ _ _ _ => rfl
      | text_cold _ _ _ _ run => have same := chilled run; exact same
    have e7 : holderOf s7 = holderOf s6 := by
      cases cold with
      | skip _ => rfl
      | cold _ _ _ run => have same := chilled run; exact same
    have e8 : holderOf next = holderOf s7 := by
      match tail with
      | .mk (unsent := unsent) (self8 := s8) (self9 := s9) (moreText := more) _ armed settled _ =>
        have persist : holderOf (sentPersist s7 built.plan unsent now changed).1 = holderOf s7 := by
          unfold sentPersist
          repeat' split
          all_goals rfl
        have a8 : holderOf s8 = holderOf (sentPersist s7 built.plan unsent now changed).1 := by
          cases armed with
          | off _ => rfl
          | on _ run => rw [arm_idle_eq] at run; obtain rfl := Library.ok_inj run; rfl
        have a9 : holderOf s9 = holderOf s8 := by cases settled <;> rfl
        unfold sentFinalRow
        split <;> exact a9.trans (a8.trans persist)
    obtain ⟨early, was⟩ := Prod.mk.inj (e2.trans e1)
    obtain ⟨was, before⟩ := Prod.mk.inj was
    obtain ⟨mid, now⟩ := Prod.mk.inj e4
    obtain ⟨now, still⟩ := Prod.mk.inj now
    obtain ⟨late, is⟩ := Prod.mk.inj (e8.trans (e7.trans e6))
    obtain ⟨is, after⟩ := Prod.mk.inj is
    refine ⟨late.trans (e5.1.trans (mid.trans (e3.1.trans early))), ?_, ?_⟩
    · rw [is, e5.2.1, now, ← was]; exact e3.2.1
    · rw [after, ← before, ← e3.2.2, ← still]; exact e5.2.2

end TcpLayerSentFrame
