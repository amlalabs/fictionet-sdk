module

public import FictionetLayerTcp.Groups.assemble_Run_EMPTY

@[expose] public section

/-! # Constants of `assemble.rs`

`assemble.Run.EMPTY_eq` states the empty run constant as the translation
writes it. It is the only proof that unfolds `assemble.Run.EMPTY`. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace fictionet_layer_tcp

/-- `assemble.Run.EMPTY` is the zero-length run at zero. -/
theorem assemble.Run.EMPTY_eq :
    assemble.Run.EMPTY = ({ start := 0#u64, «end» := 0#u64 } : assemble.Run) := by
  unfold assemble.Run.EMPTY
  rfl

end fictionet_layer_tcp
