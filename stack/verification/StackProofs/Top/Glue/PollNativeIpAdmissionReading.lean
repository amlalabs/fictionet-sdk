import StackProofs.Top.Glue.PollNativeIpAdmissionView
import StackProofs.Effect.Tx.Memory
import StackProofs.Lemmas.StackMemory
import StackProofs.Effect.Stack.DrainNotice

/-! What the stack's IP host reads when it checks an owed message. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- What the stack's IP host has now. -/
def ipAdmissionView (host : StackDifftest.StackHost R MB) : IpAdmissionView where
  config := host.config
  addresses4 := host.v4.val.take host.v4_len.val
  addresses6 := host.v6.val.take host.v6_len.val
  routes4 := host.routes4.val.take host.routes4_len.val
  routes6 := host.routes6.val.take host.routes6_len.val
  redirect4 := redirOf host
  stored := host.now

end StackGlue.Poll
