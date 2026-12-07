import FictionetLayerTcp.Groups.conn_Nagle_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Nagle value preserves it. -/
theorem conn.Nagle.clone_eq (value : conn.Nagle) :
    conn.Nagle.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Nagle.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
