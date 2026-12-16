import StackProofs.Top.Glue.PollNativeIpAdmissionRecheck
import StackProofs.Effect.Tx.Memory
import StackProofs.Lemmas.StackMemory
import StackProofs.Effect.Stack.DrainNotice

/-! The reading of the stack's own IP host. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip IpLayerHost
open StackEffect.Tx (ipMem)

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

/-- The reading is the native one while the two address counts fit their places. -/
theorem ipAdmissionView_reads (host : StackDifftest.StackHost R MB)
    (fits4 : host.v4_len.val ≤ 4) (fits6 : host.v6_len.val ≤ 4) :
    IpAdmissionReads (ipMem R MB) host (ipAdmissionView host) :=
  ⟨rfl, rfl, rfl,
    ⟨host.v4.to_slice, rfl, by simpa using fits4, by simp [ipAdmissionView]⟩,
    ⟨host.v6.to_slice, rfl, by simpa using fits6, by simp [ipAdmissionView]⟩,
    ⟨host.routes4.to_slice, rfl, by simp [ipAdmissionView]⟩,
    ⟨host.routes6.to_slice, rfl, by simp [ipAdmissionView]⟩⟩

end StackGlue.Poll
