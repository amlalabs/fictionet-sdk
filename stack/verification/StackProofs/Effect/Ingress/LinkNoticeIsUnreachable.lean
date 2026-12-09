import FictionetStack.Groups.link_notice_is_unreachable

/-! # Link notice classification
The equation records the translated call directly. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

theorem link_notice_is_unreachable_eq
    (record : fictionet_interface_packets.ToIp (Slice U8)) :
    link_notice_is_unreachable record = ok (match record with
      | .Packet _ => false
      | .Address _ => false
      | .Unreachable _ => true
      | .Parameters _ => false) := by
  cases record <;> rfl

end StackEffect
