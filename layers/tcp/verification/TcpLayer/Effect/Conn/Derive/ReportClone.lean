import FictionetLayerTcp.Groups.conn_Report

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a Report value preserves it. -/
theorem conn.Report.clone_eq (value : conn.Report) :
    conn.Report.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.Report.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
