module

public import FictionetStack.Groups.Stack_has_group6

@[expose] public section

/-! The exact result equation for `has_group6`. This is its defining proof. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

theorem has_group6_eq (self : Stack R MB) (group : Std.U128) :
    Stack.has_group6 self group =
  (do
      fictionet_layer_ip.Host.has_group6
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        self.ip.host group) := by
  rfl

end StackEffect
