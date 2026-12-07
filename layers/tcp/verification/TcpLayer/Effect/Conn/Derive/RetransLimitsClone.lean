import FictionetLayerTcp.Groups.conn_RetransLimits_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a RetransLimits value preserves it. -/
theorem conn.RetransLimits.clone_eq (value : conn.RetransLimits) :
    conn.RetransLimits.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.RetransLimits.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
