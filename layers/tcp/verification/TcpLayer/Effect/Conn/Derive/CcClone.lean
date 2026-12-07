import FictionetLayerTcp.Groups.conn_Cc_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Cc value preserves it. -/
theorem conn.Cc.clone_eq (value : conn.Cc) :
    conn.Cc.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Cc.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
