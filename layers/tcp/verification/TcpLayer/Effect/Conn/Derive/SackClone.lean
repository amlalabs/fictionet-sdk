import FictionetLayerTcp.Groups.conn_Sack_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Sack value preserves it. -/
theorem conn.Sack.clone_eq (value : conn.Sack) :
    conn.Sack.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Sack.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
