import FictionetLayerTcp.Groups.conn_FirstSynAck_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a FirstSynAck value preserves it. -/
theorem conn.FirstSynAck.clone_eq (value : conn.FirstSynAck) :
    conn.FirstSynAck.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.FirstSynAck.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
