import FictionetLayerTcp.Groups.conn_Ecn_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Ecn value preserves it. -/
theorem conn.Ecn.clone_eq (value : conn.Ecn) :
    conn.Ecn.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Ecn.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
