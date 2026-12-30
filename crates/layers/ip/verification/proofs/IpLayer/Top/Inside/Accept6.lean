import IpLayer.Top.Admission.Accept6
import IpLayer.Top.Form.InHost

/-! # Over IPv6 a host accepts and hands up the same inside as from a link -/

open Aeneas Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {cfg : HostConfig} {p : List UInt8}

theorem accepted6_inside {protocol position : Nat} :
    Accepted6 (insideHost cfg) p protocol position ↔ Accepted6 cfg p protocol position := by
  unfold Accepted6
  rw [show walkFrom (insideHost cfg) = walkFrom cfg from walkFrom_same rfl rfl]
  rfl

theorem recv6_inside {group : Bool} {out : Upward} : Recv6 (insideHost cfg) p group out ↔ Recv6 cfg p group out := by
  have same : Accepted6 (insideHost cfg) = Accepted6 cfg := funext₃ fun _ _ _ => propext accepted6_inside
  unfold Recv6
  rw [same]
  rfl

theorem handBack6From_inside {wide : HostConfig} {ch : Whole.Choices} {now : Nat} {past : List Nat} {group : Bool}
    {why : Whole.HandBack} {owe : Option StackBoundary.Frame} :
    HandBack6From (insideHost wide) (insideHost cfg) ch now past p group why owe ↔
      HandBack6From wide cfg ch now past p group why owe := by
  unfold HandBack6From
  simp only [accepted6_inside]
  cases why <;> rfl

end IpLayerTop
