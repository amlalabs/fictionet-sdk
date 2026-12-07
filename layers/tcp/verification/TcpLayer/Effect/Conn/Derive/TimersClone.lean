import FictionetLayerTcp.Groups.conn_Timers_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Timers value preserves it. -/
theorem conn.Timers.clone_eq (value : conn.Timers) :
    conn.Timers.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Timers.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
