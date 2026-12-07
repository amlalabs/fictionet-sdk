import FictionetLayerTcp.Groups.conn_FirstHandoff_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a FirstHandoff value preserves it. -/
theorem conn.FirstHandoff.clone_eq (value : conn.FirstHandoff) :
    conn.FirstHandoff.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.FirstHandoff.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
