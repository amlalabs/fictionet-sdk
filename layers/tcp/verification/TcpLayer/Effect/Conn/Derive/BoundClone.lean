import FictionetLayerTcp.Groups.conn_Bound_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Bound value preserves it. -/
theorem conn.Bound.clone_eq (value : conn.Bound) :
    conn.Bound.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Bound.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
