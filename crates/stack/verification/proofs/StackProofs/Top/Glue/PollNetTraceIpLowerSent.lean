import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNetTraceIpLower
import StackProofs.Top.Glue.PollPublicPollJoinLowerSent

/-! # The listed calls of a lower step send what the step law says was sent

`PublicLowerStepLaw` reads the message off the native functions (`lowerStepSent`), and
`lowerStepCalls` lists the calls of IP along the same functions. Only `emit` sends one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize} {D : Type}

theorem ipCallsSent_append (a b : List (IpCallAt R MB)) : ipCallsSent (a ++ b) = ipCallsSent a ++ ipCallsSent b :=
  List.filterMap_append

private theorem lowerIpCalls_silent {s : stackOn! lm R MB} {calls : List (IpCallAt R MB)} (made : lowerIpCalls s = ok calls) :
    ipCallsSent calls = [] := by
  unfold lowerIpCalls at made
  obtain ⟨⟨offered, _⟩, _, made⟩ := Library.bind_ok_inv made
  cases offered with
  | none => cases Library.ok_inj made; rfl
  | some =>
    obtain ⟨⟨sending, _⟩, _, made⟩ := Library.bind_ok_inv made
    cases sending with
    | Now => cases Library.ok_inj made; rfl
    | Never =>
      obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
      cases Library.ok_inj made; rfl
    | Later =>
      obtain ⟨⟨step, _⟩, _, made⟩ := Library.bind_ok_inv made
      rcases step with _ | _ | (_ | _)
      · cases Library.ok_inj made; rfl
      · cases Library.ok_inj made; rfl
      · cases Library.ok_inj made; rfl
      · obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
        obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
        obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
        cases Library.ok_inj made; rfl

private theorem lowerRestCalls_silent {s : stackOn! lm R MB} {calls : List (IpCallAt R MB)}
    (made : lowerRestCalls s = ok calls) : ipCallsSent calls = [] := by
  unfold lowerRestCalls at made
  obtain ⟨due, _, made⟩ := Library.bind_ok_inv made
  cases due with
  | true => exact lowerIpCalls_silent made
  | false =>
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    cases Library.ok_inj made; rfl

private theorem lowerPrepareCalls_silent {s : stackOn! lm R MB} {calls : List (IpCallAt R MB)}
    (made : lowerPrepareCalls s = ok calls) : ipCallsSent calls = [] := by
  unfold lowerPrepareCalls at made
  obtain ⟨due, _, made⟩ := Library.bind_ok_inv made
  cases due with
  | true =>
    obtain ⟨⟨plan, _⟩, _, made⟩ := Library.bind_ok_inv made
    cases plan with
    | none => exact lowerRestCalls_silent made
    | some => cases Library.ok_inj made; rfl
  | false =>
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    exact lowerRestCalls_silent made

private theorem lowerEmitCalls_link {s : stackOn! lm R MB} {plan : tx.LinkPlan} {out : Slice U8}
    {calls : List (IpCallAt R MB)} (made : lowerEmitCalls s (.Link plan) out = ok calls) : ipCallsSent calls = [] := by
  unfold lowerEmitCalls at made
  dsimp only at made
  split at made
  · obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    cases Library.ok_inj made; rfl
  · cases Library.ok_inj made; rfl

private theorem lowerEmitCalls_ip {s : stackOn! lm R MB} {plan : tx.IpOnlyPlan} {out : Slice U8}
    {calls : List (IpCallAt R MB)} (made : lowerEmitCalls s (.Ip plan) out = ok calls) :
    lowerEmitSent s plan out = ok (ipCallsSent calls) := by
  unfold lowerEmitCalls at made
  unfold lowerEmitSent
  dsimp only at made
  split at made
  · rename_i room
    rw [ite_eq_left room]
    obtain ⟨⟨part, _⟩, opened, made⟩ := Library.bind_ok_inv made
    obtain ⟨⟨after, written⟩, wrote, made⟩ := Library.bind_ok_inv made
    cases Library.ok_inj made
    rw [opened]
    simp only [bind_ok, uncurry_apply_pair]
    rw [wrote]
    simp only [bind_ok, uncurry_apply_pair]
    simp only [ipCallsSent, List.filterMap]
    generalize (icmp.Icmp.front (ipMem R MB) s.ip.host.icmp).match = front
    rcases front with (_ | _) | _ | _ <;> rfl
  · rename_i room
    rw [ite_eq_right room]
    cases Library.ok_inj made; rfl

/-- **The calls listed for a lower step send exactly `lowerStepSent`.** -/
theorem lowerStepCalls_sent {driver : device.Device D} {now : time.Instant} {s : stackOn! lm R MB} {dev : D}
    {calls : List (IpCallAt R MB)} (made : lowerStepCalls driver now s dev = ok calls) :
    lowerStepSent driver now s dev = ok (ipCallsSent calls) := by
  unfold lowerStepCalls at made
  unfold lowerStepSent
  obtain ⟨first, prepare, made⟩ := Library.bind_ok_inv made
  have silent := lowerPrepareCalls_silent prepare
  obtain ⟨⟨plan, ready⟩, prepared, made⟩ := Library.bind_ok_inv made
  rw [prepared]
  simp only [bind_ok, uncurry_apply_pair] at made ⊢
  cases plan with
  | none => cases Library.ok_inj made; rw [silent]
  | some step =>
    obtain ⟨size, sized, made⟩ := Library.bind_ok_inv made
    obtain ⟨⟨room, back⟩, asked, made⟩ := Library.bind_ok_inv made
    simp only [uncurry_apply_pair] at made
    cases step with
    | Link plan =>
      cases room with
      | none => cases Library.ok_inj made; rw [silent]
      | some =>
        obtain ⟨_, emit, made⟩ := Library.bind_ok_inv made
        cases Library.ok_inj made
        rw [ipCallsSent_append, silent, lowerEmitCalls_link emit]; rfl
    | Ip plan =>
      dsimp only
      rw [sized, bind_ok, asked]
      simp only [bind_ok, uncurry_apply_pair]
      cases room with
      | none => cases Library.ok_inj made; rw [silent]
      | some =>
        obtain ⟨_, emit, made⟩ := Library.bind_ok_inv made
        cases Library.ok_inj made
        rw [ipCallsSent_append, silent, List.nil_append]
        exact lowerEmitCalls_ip emit

#print axioms lowerStepCalls_sent

end StackGlue.Poll
