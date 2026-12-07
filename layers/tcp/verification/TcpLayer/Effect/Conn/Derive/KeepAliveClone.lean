import FictionetLayerTcp.Groups.conn_KeepAlive_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a KeepAlive value preserves it. -/
theorem conn.KeepAlive.clone_eq (value : conn.KeepAlive) :
    conn.KeepAlive.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.KeepAlive.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
