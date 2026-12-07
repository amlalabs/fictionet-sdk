import FictionetLayerTcp.Groups.conn_Idle_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Idle value preserves it. -/
theorem conn.Idle.clone_eq (value : conn.Idle) :
    conn.Idle.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Idle.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
