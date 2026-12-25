import StackProofs.Acceptance.WholeStack

/-! # The frame that went out, of what the device passed -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace StackAccept

/-- The frame that went. -/
def wentOf : Passed → Option (List U8)
  | .went frame => some frame
  | .came _ => none

end StackAccept
