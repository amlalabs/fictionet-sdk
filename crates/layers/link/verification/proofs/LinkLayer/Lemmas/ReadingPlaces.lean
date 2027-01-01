import LinkLayer.Top.Reading

/-! # The places for the neighbors of ARP are those of the link's table

For Link's own proofs: outside Link the reading stays closed. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

theorem reading_neighbours (s : lm.State) : (reading s).places.neighbours = s.neighbours.val.length := by
  unfold reading; rfl

#print axioms reading_neighbours

end LinkLayerTop
