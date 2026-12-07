import FictionetLayerTcp.Groups.conn_Incarnation_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Incarnation value preserves it. -/
theorem conn.Incarnation.clone_eq (value : conn.Incarnation) :
    conn.Incarnation.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Incarnation.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
