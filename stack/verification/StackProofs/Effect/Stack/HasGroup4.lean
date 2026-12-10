module

public import FictionetStack.Groups.Stack_has_group4

@[expose] public section

/-! The exact result equation for `has_group4`. This is its defining proof. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

theorem has_group4_eq (self : Stack) (group : Std.U32) :
    Stack.has_group4 self group =
  (do
      fictionet_layer_ip.Host.has_group4
        IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
        self.ip.host group) := by
  rfl

end StackEffect
