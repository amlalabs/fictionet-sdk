import FictionetLayerTcp.Groups.conn_Isn_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Isn value preserves it. -/
theorem conn.Isn.clone_eq (value : conn.Isn) :
    conn.Isn.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Isn.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
