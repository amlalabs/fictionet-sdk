import FictionetStack.Groups.Stack_deliver_short_eth_loop

/-! # DeliverShortEthLoop readback

The equation records the translated call directly. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

theorem deliver_short_eth_loop_eq
  (frame : Slice Std.U8) (padded : Array Std.U8 60#usize) (i : Std.Usize) :

  Stack.deliver_short_eth_loop frame padded i =
    ((do
      let i1 := Slice.len frame
      if (i < i1) && (i < fictionet_layer_link.MIN_FRAME)
      then
        let i2 ← Slice.index_usize frame i
        let a ← Array.update padded i i2
        let i3 ← i + 1#usize
        Stack.deliver_short_eth_loop frame a i3
      else ok padded
    ) : Result (Array Std.U8 60#usize)) := by rw [Stack.deliver_short_eth_loop]

end StackEffect
