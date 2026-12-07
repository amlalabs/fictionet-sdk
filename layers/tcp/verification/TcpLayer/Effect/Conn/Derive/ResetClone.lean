import FictionetLayerTcp.Groups.conn_Reset_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Reset value preserves it. -/
theorem conn.Reset.clone_eq (value : conn.Reset) :
    conn.Reset.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Reset.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
