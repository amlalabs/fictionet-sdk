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

/-- The addresses the view has, by the host's own tables. -/
theorem ipAdmissionView_addresses6 {host : StackDifftest.StackHost im} {e6 : Addresses6}
    (held : host.v6.to_slice.val.take host.v6_len.val = e6.held)
    (networks : e6.configured = configuredCidrs host.six)
    (duplicates : e6.duplicates = duplicateCidrs host.six) : (ipAdmissionView host).addresses6 = e6 := by
  cases e6
  simp only [ipAdmissionView, Addresses6.mk.injEq]
  exact ⟨by simpa only [Array.val_to_slice] using held, networks.symm, duplicates.symm⟩

end StackGlue.Poll
