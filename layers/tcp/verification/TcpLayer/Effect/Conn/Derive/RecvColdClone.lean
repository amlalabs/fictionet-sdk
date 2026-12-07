import FictionetLayerTcp.Groups.conn_RecvCold_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a RecvCold value preserves it. -/
theorem conn.RecvCold.clone_eq (value : conn.RecvCold) :
    conn.RecvCold.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.RecvCold.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
