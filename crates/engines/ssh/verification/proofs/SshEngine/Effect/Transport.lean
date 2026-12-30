import SshEngine.Effect.Packets
import FictionetEngineSsh.Groups.step_Ssh_take_above
import FictionetEngineSsh.Groups.auth_Ssh_unimplemented
import FictionetEngineSsh.Groups.step_Ssh_flush_plan

/-! The application command, automatic replies and transport queue. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshEngine

variable {B W A N M : Type} (buf : world.Bytes B) (w : world.World W B N M)
  (a : world.Accounts A B) (s : engine.Ssh B W A N M)

open ReceiveBufferProofs (bind_ok_inv)

theorem generic (hs : engine.Ssh.strict_sending buf w a s = ok true)
    (m : types.Msg B N) (now : fictionet_core.Time) :
    step.Ssh.take_above buf w a s now (.SendGeneric m) =
      ok (.Err (if s.transport_ready.len < s.settings.transport_limit then .Refused
        else .Busy (.SendGeneric m)), s) := by
  have hg : ∃ b, step.is_generic m = ok b := by cases m <;> exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := hg
  have refused : step.Ssh.on_send_generic buf w a s m = ok (.Refused, s) := by
    simp only [step.Ssh.on_send_generic, hb, hs, bind_ok]
    split_ifs <;> rfl
  simp only [step.Ssh.take_above, step.Ssh.command_room, step.Ssh.transport_room,
    ring.Ring.impl.len, bind_ok, step.Ssh.command, refused, decide_eq_true_eq]
  split <;> rfl

theorem defer (hs : engine.Ssh.strict_sending buf w a s = ok true) (seq : U32) :
    auth.Ssh.unimplemented buf w a s seq =
      engine.Ssh.hold buf w a s (.Unimplemented seq) := by
  rw [auth.Ssh.unimplemented, hs, bind_ok]
  rfl

def aborts : step.Flush B N → Prop
  | .Disconnect _ => True
  | _ => False

def frontNumber (n : U8) : Prop :=
  ∃ m, ring.Ring.front s.transport_ready = ok (some m) ∧ types.Msg.number m = ok n

structure Selection (room : Bool) (plan : step.Flush B N) : Prop where
  transport : plan = .Transport
  space : room = true
  allowed : ∃ n, frontNumber s n ∧ engine.Ssh.transport_send_allowed buf w a s n = ok true

theorem selected (room : Bool) (plan : step.Flush B N) (live : ¬ aborts plan)
    (h : step.Ssh.transport_plan buf w a s room = ok (some plan)) :
    Selection buf w a s room plan := by
  rw [step.Ssh.transport_plan] at h
  split at h
  · simp at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  cases o with
  | none => simp at h
  | some m =>
    obtain ⟨spent, _, h⟩ := bind_ok_inv h
    cases spent
    · obtain ⟨n, hn, h⟩ := bind_ok_inv h
      obtain ⟨fits, _, h⟩ := bind_ok_inv h
      cases fits
      · simp only [Bool.false_eq_true, ite_false] at h
        split_ifs at h <;> simp at h <;> subst plan <;> exact (live trivial).elim
      cases room
      · simp at h
      obtain ⟨pass, hp, h⟩ := bind_ok_inv h
      cases pass
      · simp at h
      simp at h
      have front : frontNumber s n := ⟨m, ho, hn⟩
      have permit : ∃ k, frontNumber s k ∧ engine.Ssh.transport_send_allowed buf w a s k = ok true :=
        ⟨n, front, hp⟩
      exact { transport := h.symm, space := rfl, allowed := permit }
    · simp at h
      subst plan
      exact (live trivial).elim

theorem transport_only (hm : s.send_material = none) (plan : step.Flush B N)
    (live : ¬ aborts plan) (h : step.Ssh.flush_plan buf w a s = ok (some plan)) :
    step.Ssh.transport_plan buf w a s true = ok (some plan) ∧
      s.output.len.val < s.settings.output_limit.val := by
  have service : engine.Ssh.may_send_service buf w a s = ok false := by
    rw [engine.Ssh.may_send_service, hm]
    rfl
  rw [step.Ssh.flush_plan] at h
  split at h
  · simp at h
  obtain ⟨free, output, h⟩ := bind_ok_inv h
  obtain ⟨room, available, h⟩ := bind_ok_inv h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  cases o with
  | some p =>
    simp at h
    subst p
    have yes := (selected buf w a s room plan live ho).space
    subst room
    refine ⟨ho, ?_⟩
    cases free with
    | false => simp at available
    | true =>
      simp only [step.Ssh.output_room, ring.Ring.impl.len, bind_ok, Result.ok.injEq, decide_eq_true_eq] at output
      exact (UScalar.lt_equiv _ _).mp output
  | none =>
    obtain ⟨r, _, h⟩ := bind_ok_inv h
    cases r with
    | none => simp at h
    | some r =>
      simp only [service, bind_ok, Bool.false_eq_true, ite_false] at h
      cases r <;> obtain ⟨m, _, h⟩ := bind_ok_inv h <;> cases m
      all_goals try solve | simp at h
      case' Held.some => obtain ⟨_, _, h⟩ := bind_ok_inv h
      all_goals
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split_ifs at h <;> simp at h <;> subst plan <;> exact (live trivial).elim

end SshEngine
