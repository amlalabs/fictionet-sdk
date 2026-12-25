import IpLayer.Top.Form.Rfc
import IpLayer.Top.Runs.Owed

/-! # An event that makes a message has a time

Only a call that joins or leaves a group makes its message at no time of its own. -/

set_option autoImplicit false

namespace IpLayerTop

theorem owedMade_timed {c₀ : fictionet_layer_ip.Config} {e : IpNativeRoutedEv} {f : StackBoundary.Frame} (made : f ∈ owedMade e)
    (called : ∀ change, e ≠ .evolved (.setting (.group change))) : ∃ t, ipNativeRoutedTime c₀ e = some t := by
  cases e with
  | evolved e =>
    cases e with
    | setting ev => cases ev <;> first | exact absurd rfl (called _) | cases made
    | normal ev | routed ev | routedWrap4 ev | routedWrap6 ev | taken ev =>
      cases ev <;> first | exact ⟨_, rfl⟩ | cases made
    | _ => first | exact ⟨_, rfl⟩ | cases made
  | _ => exact ⟨_, rfl⟩

#print axioms owedMade_timed

end IpLayerTop
