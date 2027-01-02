import StackProofs.Acceptance.OnMemory

/-! # What no step of a transport writes in the stack -/

open Aeneas Aeneas.Std
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackGlue.Poll

/-- The clock of the poll, and whether the last frame was one of the layers below. -/
abbrev stepsLeave {lm : _root_.Link.Calls.LinkMemory} {im : IpMemory} (s : stackOn! lm im) : U64 × Bool := (s.last_now, s.own_last)

end StackGlue.Poll
