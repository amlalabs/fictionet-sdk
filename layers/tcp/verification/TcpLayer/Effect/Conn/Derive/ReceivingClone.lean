import FictionetLayerTcp.Groups.conn_Receiving_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Receiving value preserves it. -/
theorem conn.Receiving.clone_eq (value : conn.Receiving) :
    conn.Receiving.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Receiving.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
