import FictionetLayerTcp.Groups.conn_Scaling_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Scaling value preserves it. -/
theorem conn.Scaling.clone_eq (value : conn.Scaling) :
    conn.Scaling.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Scaling.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
