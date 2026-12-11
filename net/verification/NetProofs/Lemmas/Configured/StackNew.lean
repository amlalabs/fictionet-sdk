import FictionetStack.Groups.Stack_configure_loop0
import FictionetStack.Groups.Stack_set_loopback

/-! # Native stack initialization for the facade -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace NetTopCore

/-- The native initialization calls that supply the stack used by `Interface::new`. -/
def netStackNew (R MB : Usize) (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize)
    (mtu : Usize) (loopback : Bool) (sources : fictionet_layer_link.Sources) :
    Result (Option (Stack R MB)) := do
  let created ← Stack.new R MB medium address mtu sources 0#u64
  match created with
  | none => ok none
  | some initialized =>
    let stack ← Stack.set_loopback initialized loopback
    ok (some stack)

end NetTopCore
