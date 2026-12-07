import FictionetLayerTcp.Groups.conn_Sending_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Sending value preserves it. -/
theorem conn.Sending.clone_eq (value : conn.Sending) :
    conn.Sending.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Sending.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
