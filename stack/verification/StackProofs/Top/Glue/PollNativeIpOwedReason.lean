import StackProofs.Top.Glue.PollNativeIpAdmissionCalls

/-! The state after `unsent` does not show the reason, so the book says where the reason comes
from: it is the argument of the very call. A message that left with another reason fits no run
of that call. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {call : IpCallAt R MB} {host after : StackDifftest.StackHost R MB} {book next : IpOwedBook}
  {checks : List IpOwedCheck}

/-- What left during a step left by that call: an `unsent` message with the reason the call was
given, and a `sent` one only by `emit`. -/
def IpOwedLeft.By (call : IpCallAt R MB) (gone : IpOwedLeft) : Prop :=
  match gone.how with
  | .unsent why => call.op = .unsent why
  | .sent => ∃ out written, call.op = .emit out written
  | _ => True

theorem IpOwedStep.left_by (step : IpOwedStep call host book after next checks) :
    ∃ more, next.left = book.left ++ more ∧ ∀ gone ∈ more, gone.By call := by
  cases step with
  | quiet | made | redirected | ignored => exact ⟨[], (List.append_nil _).symm, fun _ listed => nomatch listed⟩
  | rechecked stage =>
    refine ⟨_, rfl, fun gone listed => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp listed
    trivial
  | sent oldest op => exact ⟨_, rfl, fun gone listed => by cases List.mem_singleton.mp listed; exact ⟨_, _, op⟩⟩
  | unsent op _ oldest => exact ⟨_, rfl, fun gone listed => by cases List.mem_singleton.mp listed; exact op⟩
  | outgrown | unreachable =>
    refine ⟨_, rfl, fun gone listed => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp listed
    trivial

/-- Every message that left during one native call left by that call, with its own reason. -/
theorem IpOwedRun.left_by (run : IpOwedRun call host book after next checks) :
    ∃ more, next.left = book.left ++ more ∧ ∀ gone ∈ more, gone.By call := by
  induction run with
  | refl => exact ⟨[], (List.append_nil _).symm, fun _ listed => nomatch listed⟩
  | step first _ _ ih =>
    obtain ⟨one, is, each⟩ := first.left_by
    obtain ⟨rest, are, every⟩ := ih
    exact ⟨one ++ rest, by rw [are, is, List.append_assoc], fun gone listed =>
      (List.mem_append.mp listed).elim (each gone) (every gone)⟩

/-- The same over the whole call. -/
theorem IpCallAt.Goes.left_by (goes : call.Goes book next) :
    ∃ more, next.left = book.left ++ more ∧ ∀ gone ∈ more, gone.By call :=
  goes.elim fun _ run => run.2.left_by

#print axioms IpOwedRun.left_by

end StackGlue.Poll
