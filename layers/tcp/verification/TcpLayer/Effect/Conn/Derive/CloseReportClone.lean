import FictionetLayerTcp.Groups.conn_CloseReport_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a CloseReport value preserves it. -/
theorem conn.CloseReport.clone_eq (value : conn.CloseReport) :
    conn.CloseReport.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.CloseReport.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
