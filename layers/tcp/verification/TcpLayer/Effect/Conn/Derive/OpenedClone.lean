import FictionetLayerTcp.Groups.conn_Opened_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Opened value preserves it. -/
theorem conn.Opened.clone_eq (value : conn.Opened) :
    conn.Opened.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Opened.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
