import LayerLinkAcceptance.Sample
import StackProofs.Effect.Stack.LinkLayer

/-! # The link's sample memory is large enough for `link_layer` -/

namespace StackEffect

theorem sampleOwned_room : LinkRoom LinkLayerAcceptance.ownedArenas :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end StackEffect
