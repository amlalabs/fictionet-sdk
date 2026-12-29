import StackProofs.Acceptance.OnMemory
import FictionetStack
import IpLayer.Lemmas.Build.Loopback

/-! The stack applies the device's loopback capability to its IP host. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory}

theorem set_loopback_eq (stack : stackOn! lm im) (loopback : Bool) :
    Stack.set_loopback lm.mem im.mem stack loopback =
      ok { stack with ip := IpLayerBuild.withLoopback stack.ip loopback } := by
  simp only [Stack.set_loopback, fictionet_layer_ip.Ip.set_loopback, IpLayerBuild.withLoopback, bind_ok]

end StackEffect
