import FictionetLayerTcp.Groups.conn_RecoveryExit_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a RecoveryExit value preserves it. -/
theorem conn.RecoveryExit.clone_eq (value : conn.RecoveryExit) :
    conn.RecoveryExit.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.RecoveryExit.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
