import StackProofs.Top.Glue.PollNativeIpAdmissionReading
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
