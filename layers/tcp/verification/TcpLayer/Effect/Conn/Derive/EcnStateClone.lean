import FictionetLayerTcp.Groups.conn_EcnState_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a EcnState value preserves it. -/
theorem conn.EcnState.clone_eq (value : conn.EcnState) :
    conn.EcnState.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.EcnState.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
