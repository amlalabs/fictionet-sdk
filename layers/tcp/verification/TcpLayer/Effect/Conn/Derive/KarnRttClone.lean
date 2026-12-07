import FictionetLayerTcp.Groups.conn_KarnRtt_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a KarnRtt value preserves it. -/
theorem conn.KarnRtt.clone_eq (value : conn.KarnRtt) :
    conn.KarnRtt.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.KarnRtt.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
