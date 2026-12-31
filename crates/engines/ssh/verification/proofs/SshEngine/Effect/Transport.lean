import SshEngine.Effect.Packets
import FictionetEngineSsh.Groups.step_Server_take_above
import FictionetEngineSsh.Groups.step_Server_flush_plan

/-! The application command and transport queue. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshEngine

variable {B W A N M : Type} (buf : world.Bytes B) (w : world.World W B N M)
  (a : world.Accounts A B) (s : engine.Server B W A N M)

open ReceiveBufferProofs (bind_ok_inv)

theorem generic (hs : engine.Server.strict_sending buf w a s = ok true)
    (m : types.Msg B N) (now : fictionet_core.Time) :
    step.Server.take_above buf w a s now (.SendGeneric m) =
      ok (.Err (if s.transport_ready.len < s.settings.transport_messages then .Refused
        else .Busy (.SendGeneric m)), s) := by
  have hg : ∃ b, step.is_generic m = ok b := by cases m <;> exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := hg
  have refused : step.Server.on_send_generic buf w a s m = ok (.Refused, s) := by
    simp only [step.Server.on_send_generic, hb, hs, bind_ok]
    split_ifs <;> rfl
  simp only [step.Server.take_above, step.Server.command_room, step.Server.transport_room,
    ring.Ring.impl.len, bind_ok, step.Server.command, refused, decide_eq_true_eq]
  split <;> rfl

def aborts : step.Flush B N → Prop
  | .Disconnect _ => True
  | _ => False

def frontNumber (n : U8) : Prop :=
  ∃ m, ring.Ring.front s.transport_ready = ok (some m) ∧ types.Msg.number m = ok n

structure Selection (room : Bool) (plan : step.Flush B N) : Prop where
  transport : plan = .Transport
  space : room = true
  allowed : ∃ n, frontNumber s n ∧ engine.Server.transport_send_allowed buf w a s n = ok true

theorem selected (room : Bool) (plan : step.Flush B N) (live : ¬ aborts plan)
    (h : step.Server.transport_plan buf w a s room = ok (some plan)) :
    Selection buf w a s room plan := by
  rw [step.Server.transport_plan] at h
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
      have permit : ∃ k, frontNumber s k ∧ engine.Server.transport_send_allowed buf w a s k = ok true :=
        ⟨n, front, hp⟩
      exact { transport := h.symm, space := rfl, allowed := permit }
    · simp at h
      subst plan
      exact (live trivial).elim

theorem transport_only (hm : s.send_material = none) (plan : step.Flush B N)
    (live : ¬ aborts plan) (h : step.Server.flush_plan buf w a s = ok (some plan)) :
    step.Server.transport_plan buf w a s true = ok (some plan) ∧
      s.output.len.val < s.settings.outputs.val := by
  have service : engine.Server.may_send_service buf w a s = ok false := by
    rw [engine.Server.may_send_service, hm]
    rfl
  rw [step.Server.flush_plan] at h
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
      simp only [step.Server.output_room, ring.Ring.impl.len, bind_ok, Result.ok.injEq, decide_eq_true_eq] at output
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
