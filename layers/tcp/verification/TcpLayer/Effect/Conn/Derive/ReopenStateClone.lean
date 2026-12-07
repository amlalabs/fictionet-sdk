import FictionetLayerTcp.Groups.conn_ReopenState_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a ReopenState value preserves it. -/
theorem conn.ReopenState.clone_eq (value : conn.ReopenState) :
    conn.ReopenState.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.ReopenState.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
