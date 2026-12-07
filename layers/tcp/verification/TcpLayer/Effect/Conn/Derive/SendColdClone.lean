import FictionetLayerTcp.Groups.conn_SendCold_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a SendCold value preserves it. -/
theorem conn.SendCold.clone_eq (value : conn.SendCold) :
    conn.SendCold.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.SendCold.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
