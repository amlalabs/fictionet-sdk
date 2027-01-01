import IpLayer.Top.Form.AdmissionView
import IpLayer.Top.Routes.Select4
import StackProofs.Effect.Tx.Memory
import StackProofs.Lemmas.StackMemory
import StackProofs.Effect.Stack.DrainNotice

/-! What the stack's IP host reads when it checks an owed message. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerWire IpLayerHost
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- What the stack's IP host has now. -/
def ipAdmissionView (host : StackDifftest.StackHost im) : IpAdmissionView where
  config := host.config
  addresses4 := host.v4.val.take host.v4_len.val
  addresses6 := ⟨host.v6.val.take host.v6_len.val, configuredCidrs host.six, duplicateCidrs host.six⟩
  routes4 := host.routes4.val.take host.routes4_len.val
  routes6 := host.routes6.val.take host.routes6_len.val
  default4 := host.default4.val
  default6 := host.default6.val
  redirect4 := redirOf host
  router4 := host.redirect4_router
  stored := host.now

end StackGlue.Poll
