import StackProofs.Lemmas.Driven.IpMemory
import StackProofs.Top.Glue.PollNativeIpAdmissionBook
import StackProofs.Top.Glue.PollNativeIpAdmissionMeaning
import StackProofs.Top.Glue.PollNativeIpAdmissionStack

/-! The two ways of a branch. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerDropTo
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open StackDriven (ipMem_laws)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {call : IpCallAt im} {host after : StackDifftest.StackHost im}
  {ip done : StackEffect.StackIp im}

/-- The two ways of a branch. -/
theorem branch_inv {α : Type} {c : Prop} [Decidable c] {yes no answer : Result α}
    (run : (if c then yes else no) = answer) : (c ∧ yes = answer) ∨ (¬ c ∧ no = answer) := by
  split at run
  · exact .inl ⟨by assumption, run⟩
  · exact .inr ⟨by assumption, run⟩

end StackGlue.Poll
