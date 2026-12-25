import LinkLayer.Effect.Discovery.Resolve6Now

/-! # What a lookup of an IPv6 neighbour does, for the stack -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerTop

/-- A lookup that starts none leaves the link as it was; else it is one change of the neighbour's entry. -/
theorem resolve6_now_applied {M A N O N6 R6 D6 Ow OU : Type} {mem : memory.Memory M A N O N6 R6 D6 Ow OU}
    {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64} {address : U128}
    (ran : discovery.Link.resolve6_now mem s now address = ok s') :
    s' = s ∨ ∃ after actions, discovery.Link.apply6 mem s now address after actions .No = ok s' := by
  cases (LinkEffect.resolve6_now_effect mem s now address s').mp ran with
  | stays _ => exact .inl rfl
  | asks _ _ _ _ _ _ _ run => exact .inr ⟨_, _, run⟩

end LinkLayerTop
