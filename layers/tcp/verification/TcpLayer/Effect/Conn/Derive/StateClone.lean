import FictionetLayerTcp.Groups.conn_State_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a State value preserves it. -/
theorem conn.State.clone_eq (value : conn.State) :
    conn.State.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.State.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
