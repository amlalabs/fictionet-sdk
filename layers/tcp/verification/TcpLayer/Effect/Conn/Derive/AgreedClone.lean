import FictionetLayerTcp.Groups.conn_Agreed_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Agreed value preserves it. -/
theorem conn.Agreed.clone_eq (value : conn.Agreed) :
    conn.Agreed.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Agreed.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
