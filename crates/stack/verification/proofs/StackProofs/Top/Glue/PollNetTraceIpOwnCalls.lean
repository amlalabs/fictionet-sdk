import StackProofs.Effect.Tx.PrepareIp
import StackProofs.Top.Glue.PollNetTraceIpLowerRan
import StackProofs.Top.Glue.PollRankLowerIp

/-! # The calls of a lower step are for messages of IP's own

`OwnCalls tick calls`: every call is one that sends, drops or puts off a message of IP's own, or moves its clock, and is made
at the time `tick`. A lower step makes no other (`lowerStepCalls_own`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory}

/-- A call for a message of IP's own. -/
def IpOp.own : IpOp → Prop
  | .prepare _ | .emit .. | .unsent _ | .deferredFor _ | .lowerProgress | .pathMtuClock | .clocks => True
  | _ => False

/-- A call for a transport's unit that goes to the link. -/
def IpOp.asks : IpOp → Prop
  | .header .. | .want _ | .wrap .. => True
  | _ => False

/-- Every call is for a message of IP's own, at the time `tick`. -/
def OwnCalls (tick : U64) (calls : List (IpCallAt im)) : Prop := ∀ call ∈ calls, call.now = tick ∧ call.op.own

theorem OwnCalls.none (tick : U64) : OwnCalls (im := im) tick [] := fun _ here => by cases here

theorem OwnCalls.cons {tick : U64} {call : IpCallAt im} {rest : List (IpCallAt im)}
    (first : call.now = tick ∧ call.op.own) (then_ : OwnCalls tick rest) : OwnCalls tick (call :: rest) :=
  List.forall_mem_cons.mpr ⟨first, then_⟩

theorem OwnCalls.append {tick : U64} {a b : List (IpCallAt im)} (x : OwnCalls tick a) (y : OwnCalls tick b) :
    OwnCalls tick (a ++ b) := List.forall_mem_append.mpr ⟨x, y⟩

/-- `prepare_ip` leaves the stack's clock. -/
theorem stack_prepare_ip_keeps_clock {a b : stackOn! lm im} {step : Option tx.IpStep}
    (run : tx.Stack.prepare_ip lm.mem im.mem a = ok (step, b)) : b.last_now = a.last_now := by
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
        rcases StackEffect.Tx.askRetry_ran wait with ⟨_, _, rfl⟩ | ⟨⟨_, rfl⟩, _⟩ <;> rfl
      | Never =>
        obtain ⟨_, _, branch⟩ := Library.bind_ok_inv branch
        cases Library.ok_inj branch; rfl
    exact (stack_sync_link_due_keeps sync).2.trans kept

/-- **Every call of a lower step is for a message of IP's own, at the stack's clock.** -/
theorem lowerStepCalls_own {D : Type} {driver : device.Device D} {now : fictionet_core.Time} {s : stackOn! lm im} {dev : D}
    {calls : List (IpCallAt im)} (made : lowerStepCalls driver now s dev = ok calls) : OwnCalls s.last_now calls := by
  have ipTurn {s : stackOn! lm im} {calls : List (IpCallAt im)} (made : lowerIpCalls s = ok calls) :
      OwnCalls s.last_now calls := by
    unfold lowerIpCalls at made
    obtain ⟨⟨offered, _⟩, _, made⟩ := Library.bind_ok_inv made
    simp only [uncurry_apply_pair] at made
    cases offered with
    | none => obtain rfl := Library.ok_inj made; exact .cons ⟨rfl, trivial⟩ (.none _)
    | some =>
      obtain ⟨⟨sending, _⟩, _, made⟩ := Library.bind_ok_inv made
      simp only [uncurry_apply_pair] at made
      cases sending with
      | Now => obtain rfl := Library.ok_inj made; exact .cons ⟨rfl, trivial⟩ (.none _)
      | Never =>
        obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
        obtain rfl := Library.ok_inj made; exact .cons ⟨rfl, trivial⟩ (.cons ⟨rfl, trivial⟩ (.none _))
      | Later =>
        obtain ⟨⟨step, waiting⟩, asked, made⟩ := Library.bind_ok_inv made
        simp only [uncurry_apply_pair] at made
        split at made
        · obtain ⟨⟨_, drained⟩, linked, made⟩ := Library.bind_ok_inv made
          simp only [uncurry_apply_pair] at made
          obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
          obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
          obtain rfl := Library.ok_inj made
          exact .cons ⟨rfl, trivial⟩ (.cons ⟨(stack_prepare_link_keeps linked).2.trans (stack_prepare_ip_keeps_clock asked),
              trivial⟩
            (.none _))
        · obtain rfl := Library.ok_inj made; exact .cons ⟨rfl, trivial⟩ (.none _)
  have rest {s : stackOn! lm im} {calls : List (IpCallAt im)} (made : lowerRestCalls s = ok calls) :
      OwnCalls s.last_now calls := by
    unfold lowerRestCalls at made
    obtain ⟨due, _, made⟩ := Library.bind_ok_inv made
    split at made
    · exact ipTurn made
    · obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
      obtain rfl := Library.ok_inj made; exact .cons ⟨rfl, trivial⟩ (.none _)
  have prepare {s : stackOn! lm im} {calls : List (IpCallAt im)} (made : lowerPrepareCalls s = ok calls) :
      OwnCalls s.last_now calls := by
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
  have emit {s : stackOn! lm im} {step : tx.LowerStep} {out : Slice U8} {calls : List (IpCallAt im)}
      (made : lowerEmitCalls s step out = ok calls) : OwnCalls s.last_now calls := by
    unfold lowerEmitCalls at made
    cases step <;> dsimp only at made <;> split at made
    · obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
      obtain rfl := Library.ok_inj made; exact .cons ⟨rfl, trivial⟩ (.none _)
    · obtain rfl := Library.ok_inj made; exact .none _
    · obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
      simp only [uncurry_apply_pair] at made
      obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
      simp only [uncurry_apply_pair] at made
      obtain rfl := Library.ok_inj made; exact .cons ⟨rfl, trivial⟩ (.none _)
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
      have last : OwnCalls s.last_now written := by
        rw [← prepare_lower_keeps_last_now planned]; exact emit emitted
      exact firstAt.append last

end StackGlue.Poll
