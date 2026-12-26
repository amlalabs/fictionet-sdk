import StackProofs.Top.Glue.PollNetTraceIpStill
import StackProofs.Top.Glue.PollNetTraceIpLowerRan
import StackProofs.Top.Glue.PollRankLowerIp
import StackProofs.Effect.Tx.PrepareIp

/-! # The time a step gives IP

Every call of IP that a step lists is given the stack's clock, as it was when the step began. Here
for the lists of one step: a frame, a pull, a lower step, and a step of a transport. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes linkTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Every call of the list is given the time `tick`. -/
def IpCallsAt (tick : U64) (calls : List (IpCallAt R MB)) : Prop := ∀ call ∈ calls, call.now = tick

theorem IpCallsAt.none (tick : U64) : IpCallsAt (R := R) (MB := MB) tick [] := fun _ here => by cases here

theorem IpCallsAt.cons {tick : U64} {call : IpCallAt R MB} {rest : List (IpCallAt R MB)} (first : call.now = tick)
    (then_ : IpCallsAt tick rest) : IpCallsAt tick (call :: rest) := by
  intro one here
  rcases List.mem_cons.mp here with rfl | here
  · exact first
  · exact then_ one here

theorem IpCallsAt.append {tick : U64} {a b : List (IpCallAt R MB)} (x : IpCallsAt tick a) (y : IpCallsAt tick b) :
    IpCallsAt tick (a ++ b) := fun call here => (List.mem_append.mp here).elim (x call) (y call)

/-- What a transport asks, it asks at the clock. -/
theorem IpCallsAt.of_asks {tick : U64} {calls : List (IpCallAt R MB)} (asks : ∀ call ∈ calls, call.Asks tick) :
    IpCallsAt tick calls := fun call here => (asks call here).1

section Steps

variable {T : Type} {tick : U64}

theorem IpCallsAt.noSteps : IpCallsAt tick (ipCallsOf ([] : List (IpStepMade R MB T))) := fun _ here => by
  simp [ipCallsOf] at here

theorem IpCallsAt.step {kind : IpStepKind T} {calls : List (IpCallAt R MB)} {rest : List (IpStepMade R MB T)}
    (first : IpCallsAt tick calls) (then_ : IpCallsAt tick (ipCallsOf rest)) :
    IpCallsAt tick (ipCallsOf (⟨kind, calls⟩ :: rest)) := by
  unfold ipCallsOf
  rw [List.flatMap_cons]
  exact first.append then_

theorem IpCallsAt.steps {a b : List (IpStepMade R MB T)} (x : IpCallsAt tick (ipCallsOf a))
    (y : IpCallsAt tick (ipCallsOf b)) : IpCallsAt tick (ipCallsOf (a ++ b)) := by
  unfold ipCallsOf
  rw [List.flatMap_append]
  exact x.append y

/-- Steps made only when asked: their calls are at the clock when those of the steps made are. -/
theorem StepsWhen.clocked {asked : Prop} {made : List (IpStepMade R MB T) → Prop} {steps : List (IpStepMade R MB T)}
    (when : StepsWhen asked made steps) (so : made steps → IpCallsAt tick (ipCallsOf steps)) :
    IpCallsAt tick (ipCallsOf steps) := by
  by_cases yes : asked
  · exact so (when.1 yes)
  · rw [when.2 yes]; exact .noSteps

end Steps

section Receive

variable {U : Type} {up : Upper U} {ip : StackEffect.StackIp R MB} {u : U} {now : U64} {calls : List (IpCallAt R MB)}

theorem errorTakenCalls_clocked (made : errorTakenCalls up ip u now = ok calls) : IpCallsAt now calls := by
  unfold errorTakenCalls at made
  obtain ⟨⟨lesson, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  cases lesson with
  | none => obtain rfl := Library.ok_inj made; exact .none _
  | some =>
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    obtain rfl := Library.ok_inj made; exact .cons rfl (.none _)

theorem heldCalls_clocked (made : heldCalls up ip u now = ok calls) : IpCallsAt now calls := by
  unfold heldCalls at made
  obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  obtain ⟨lesson, learned, made⟩ := Library.bind_ok_inv made
  obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
  obtain rfl := Library.ok_inj made
  exact (errorTakenCalls_clocked learned).append (.cons rfl (.none _))

theorem packetCalls_clocked {packet : fictionet_interface_packets.ToIp (Slice U8)}
    (made : packetCalls up ip u now packet = ok calls) : IpCallsAt now calls := by
  unfold packetCalls at made
  obtain ⟨_, _, made⟩ := StackEffect.RouteTold.of_run made
  obtain ⟨⟨answer, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  cases answer with
  | Done | Refused => obtain rfl := Library.ok_inj made; exact .cons rfl (.none _)
  | Held =>
    obtain ⟨_, held, made⟩ := Library.bind_ok_inv made
    obtain rfl := Library.ok_inj made
    exact .cons rfl (heldCalls_clocked held)
  | Up =>
    obtain ⟨error, _, made⟩ := Library.bind_ok_inv made
    obtain ⟨⟨why, _⟩, _, made⟩ := Library.bind_ok_inv made
    simp only [uncurry_apply_pair] at made
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    obtain ⟨lesson, learned, made⟩ := Library.bind_ok_inv made
    obtain rfl := Library.ok_inj made
    have taught : IpCallsAt now lesson := by
      cases error with
      | false => obtain rfl := Library.ok_inj learned; exact .none _
      | true => exact errorTakenCalls_clocked learned
    refine .cons rfl (IpCallsAt.append ?_ taught)
    cases why with
    | none => exact .none _
    | some => exact .cons rfl (.none _)

/-- The calls of a frame are given the stack's clock. -/
theorem frameCalls_clocked {s : Stack R MB} {frame : Slice U8} (made : frameCalls up s u frame = ok calls) :
    IpCallsAt s.last_now calls := by
  unfold frameCalls at made
  obtain ⟨⟨answer, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  cases answer with
  | Up => exact packetCalls_clocked made
  | Done =>
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    obtain rfl := Library.ok_inj made; exact .cons rfl (.none _)
  | Held | Refused => obtain rfl := Library.ok_inj made; exact .none _

theorem DrainCalls.clocked {link : StackEffect.DrainLink} (made : DrainCalls up now link ip u calls) :
    IpCallsAt now calls := by
  induction made with
  | stop => exact .none _
  | taken _ _ _ ih => exact ih
  | notice _ _ _ _ _ _ ih => exact .cons rfl (.cons rfl ih)

/-- The calls of a pull are given the stack's clock. -/
theorem PullCalls.clocked {s : Stack R MB} (made : PullCalls up s u calls) : IpCallsAt s.last_now calls := by
  unfold PullCalls at made
  split at made
  · exact DrainCalls.clocked made
  · rw [made]; exact .none _

end Receive

section Lower

/-- `prepare_ip` leaves the stack's clock. -/
theorem stack_prepare_ip_keeps_clock {a b : Stack R MB} {step : Option tx.IpStep}
    (run : tx.Stack.prepare_ip a = ok (step, b)) : b.last_now = a.last_now := by
  rw [StackEffect.Tx.prepare_ip_eq] at run
  obtain ⟨⟨offered, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases offered with
  | none => cases Library.ok_inj run; rfl
  | some =>
    obtain ⟨⟨sending, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨left, _⟩, branch, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, sync, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    have kept : left.last_now = a.last_now := by
      cases sending with
      | Now =>
        obtain ⟨_, _, branch⟩ := Library.bind_ok_inv branch
        obtain ⟨_, _, branch⟩ := Library.bind_ok_inv branch
        cases Library.ok_inj branch; rfl
      | Later =>
        obtain ⟨⟨_, _⟩, wait, branch⟩ := Library.bind_ok_inv branch
        cases Library.ok_inj branch
        rcases StackEffect.Tx.askRetry_ran wait with ⟨_, _, rfl⟩ | ⟨rfl, _⟩ <;> rfl
      | Never =>
        obtain ⟨_, _, branch⟩ := Library.bind_ok_inv branch
        cases Library.ok_inj branch; rfl
    exact (stack_sync_link_due_keeps sync).2.trans kept

/-- **Every call of a lower step is given the stack's clock.** -/
theorem lowerStepCalls_clocked {D : Type} {driver : device.Device D} {now : time.Instant} {s : Stack R MB} {dev : D}
    {calls : List (IpCallAt R MB)} (made : lowerStepCalls driver now s dev = ok calls) : IpCallsAt s.last_now calls := by
  have ipTurn {s : Stack R MB} {calls : List (IpCallAt R MB)} (made : lowerIpCalls s = ok calls) :
      IpCallsAt s.last_now calls := by
    unfold lowerIpCalls at made
    obtain ⟨⟨offered, _⟩, _, made⟩ := Library.bind_ok_inv made
    simp only [uncurry_apply_pair] at made
    cases offered with
    | none => obtain rfl := Library.ok_inj made; exact .cons rfl (.none _)
    | some =>
      obtain ⟨⟨sending, _⟩, _, made⟩ := Library.bind_ok_inv made
      simp only [uncurry_apply_pair] at made
      cases sending with
      | Now => obtain rfl := Library.ok_inj made; exact .cons rfl (.none _)
      | Never =>
        obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
        obtain rfl := Library.ok_inj made; exact .cons rfl (.cons rfl (.none _))
      | Later =>
        obtain ⟨⟨step, waiting⟩, asked, made⟩ := Library.bind_ok_inv made
        simp only [uncurry_apply_pair] at made
        split at made
        · obtain ⟨⟨_, drained⟩, linked, made⟩ := Library.bind_ok_inv made
          simp only [uncurry_apply_pair] at made
          obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
          obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
          obtain rfl := Library.ok_inj made
          exact .cons rfl (.cons ((stack_prepare_link_keeps linked).2.trans (stack_prepare_ip_keeps_clock asked))
            (.none _))
        · obtain rfl := Library.ok_inj made; exact .cons rfl (.none _)
  have rest {s : Stack R MB} {calls : List (IpCallAt R MB)} (made : lowerRestCalls s = ok calls) :
      IpCallsAt s.last_now calls := by
    unfold lowerRestCalls at made
    obtain ⟨due, _, made⟩ := Library.bind_ok_inv made
    split at made
    · exact ipTurn made
    · obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
      obtain rfl := Library.ok_inj made; exact .cons rfl (.none _)
  have prepare {s : Stack R MB} {calls : List (IpCallAt R MB)} (made : lowerPrepareCalls s = ok calls) :
      IpCallsAt s.last_now calls := by
    unfold lowerPrepareCalls at made
    obtain ⟨due, _, made⟩ := Library.bind_ok_inv made
    split at made
    · obtain ⟨⟨plan, next⟩, linked, made⟩ := Library.bind_ok_inv made
      simp only [uncurry_apply_pair] at made
      cases plan with
      | none => rw [← (stack_prepare_link_keeps linked).2]; exact rest made
      | some => obtain rfl := Library.ok_inj made; exact .none _
    · obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
      have at_ := rest made
      exact at_
  have emit {s : Stack R MB} {step : tx.LowerStep} {out : Slice U8} {calls : List (IpCallAt R MB)}
      (made : lowerEmitCalls s step out = ok calls) : IpCallsAt s.last_now calls := by
    unfold lowerEmitCalls at made
    cases step <;> dsimp only at made <;> split at made
    · obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
      obtain rfl := Library.ok_inj made; exact .cons rfl (.none _)
    · obtain rfl := Library.ok_inj made; exact .none _
    · obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
      simp only [uncurry_apply_pair] at made
      obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
      simp only [uncurry_apply_pair] at made
      obtain rfl := Library.ok_inj made; exact .cons rfl (.none _)
    · obtain rfl := Library.ok_inj made; exact .none _
  unfold lowerStepCalls at made
  obtain ⟨first, prepared, made⟩ := Library.bind_ok_inv made
  have firstAt := prepare prepared
  obtain ⟨⟨plan, ready⟩, planned, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  cases plan with
  | none => obtain rfl := Library.ok_inj made; exact firstAt
  | some =>
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    obtain ⟨⟨room, _⟩, _, made⟩ := Library.bind_ok_inv made
    simp only [uncurry_apply_pair] at made
    cases room with
    | none => obtain rfl := Library.ok_inj made; exact firstAt
    | some =>
      obtain ⟨written, emitted, made⟩ := Library.bind_ok_inv made
      obtain rfl := Library.ok_inj made
      have last : IpCallsAt s.last_now written := by
        rw [← prepare_lower_keeps_last_now planned]; exact emit emitted
      exact firstAt.append last

end Lower

end StackGlue.Poll
