import FictionetLayerTcp.Groups.conn_Answered_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Answered value preserves it. -/
theorem conn.Answered.clone_eq (value : conn.Answered) :
    conn.Answered.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Answered.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
