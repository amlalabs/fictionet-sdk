import FictionetCore.Groups.layer_Rows

/-! # What no write of a socket changes -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace UdpLayerSim

/-- `part` of the rows stays when a socket is written in its place. -/
def WritesKeep {R T α : Type} (rows : fictionet_core.layer.Rows R T) (part : R → α) : Prop :=
  ∀ t i row back row', rows.row_mut t i = ok (some row, back) → part (back (some row')) = part t

end UdpLayerSim
