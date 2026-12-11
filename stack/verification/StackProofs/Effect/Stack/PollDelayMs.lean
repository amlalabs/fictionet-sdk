import FictionetStack.Groups.tx_Stack_ip_head_waits_on_link

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

theorem poll_delay_ms_eq
  (self : Stack R MB) (raw_now_ms : Std.U64) (transport_wake : Std.U64) :
    Stack.poll_delay_ms self raw_now_ms transport_wake = (
  do
    let now ← Stack.clamped_now self raw_now_ms
    let o ← Stack.next_poll_ms self raw_now_ms transport_wake
    match o with
    | none => ok none
    | some «at» =>
      let i ← lift (core.num.U64.saturating_sub «at» now)
      ok (some i)) := by
  rfl

end StackEffect
