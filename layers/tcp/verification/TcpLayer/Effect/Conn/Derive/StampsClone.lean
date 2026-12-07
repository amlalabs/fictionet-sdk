import FictionetLayerTcp.Groups.conn_Stamps_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Stamps value preserves it. -/
theorem conn.Stamps.clone_eq (value : conn.Stamps) :
    conn.Stamps.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Stamps.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
