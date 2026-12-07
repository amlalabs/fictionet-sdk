import FictionetLayerTcp.Groups.conn_Reports_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Reports value preserves it. -/
theorem conn.Reports.clone_eq (value : conn.Reports) :
    conn.Reports.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Reports.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
