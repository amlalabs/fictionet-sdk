import FictionetLayerTcp.Groups.conn_PartialAck_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a PartialAck value preserves it. -/
theorem conn.PartialAck.clone_eq (value : conn.PartialAck) :
    conn.PartialAck.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.PartialAck.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
