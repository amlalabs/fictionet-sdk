import FictionetLayerTcp.Groups.conn_Crossing_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Crossing value preserves it. -/
theorem conn.Crossing.clone_eq (value : conn.Crossing) :
    conn.Crossing.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Crossing.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
