import FictionetStack
import IpLayer.Lemmas.Build.Loopback

/-! The stack applies the device's loopback capability to its IP host. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

theorem set_loopback_eq (stack : Stack) (loopback : Bool) :
    Stack.set_loopback stack loopback =
      ok { stack with ip := IpLayerBuild.withLoopback stack.ip loopback } := by
  unfold Stack.set_loopback IpLayerBuild.withLoopback
  rfl

end StackEffect
