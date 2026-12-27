import FictionetStack
import IpLayer.Lemmas.Build.Loopback

/-! The stack applies the device's loopback capability to its IP host. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

theorem set_loopback_eq (stack : Stack R MB) (loopback : Bool) :
    Stack.set_loopback stack loopback =
      ok { stack with ip := IpLayerBuild.withLoopback stack.ip loopback } := by
  simp only [Stack.set_loopback, fictionet_layer_ip.Ip.set_loopback, IpLayerBuild.withLoopback, bind_ok]

end StackEffect
