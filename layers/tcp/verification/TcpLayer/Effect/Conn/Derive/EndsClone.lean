import FictionetLayerTcp.Groups.conn_Ends_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Ends value preserves it. -/
theorem conn.Ends.clone_eq (value : conn.Ends) :
    conn.Ends.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Ends.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
