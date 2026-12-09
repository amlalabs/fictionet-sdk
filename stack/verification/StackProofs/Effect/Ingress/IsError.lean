import FictionetStack.Groups.is_error

/-! # Error classification effect -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- `is_error` returns `true` only for `Up.Upward (Upward.Error _ _)`. -/
theorem is_error_eq
    (record : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) :
    fictionet_stack.is_error record =
      ok (match record with
          | .Upward (.Error _ _) => true
          | _ => false) := by
  unfold fictionet_stack.is_error
  cases record with
  | Upward u => cases u <;> rfl
  | ProbeDue _ _ => rfl

end StackEffect
