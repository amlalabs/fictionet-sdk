import LinkLayer.Inv.State.Memory

/-! # The empty rows of an ARP table

A row is emptied only when a second has passed since the last request for its address (RFC 1122
section 2.3.2.1), and the empty row names no request and no time. What a place still remembers is the
failure of a resolution (`Neighbour.failed`), whether it holds an address or not. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The empty rows among `rows` name no request and no time. -/
def EmptyCleared (rows : lm.Neighbours) : Prop :=
  ∀ n ∈ rows.val, n.kept = .Empty → n.asked = .Never ∧ n.until = 0#u64

end LinkLayerArp
