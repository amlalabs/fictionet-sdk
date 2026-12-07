import FictionetLayerTcp.Groups.conn_ReportSwitch_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a ReportSwitch value preserves it. -/
theorem conn.ReportSwitch.clone_eq (value : conn.ReportSwitch) :
    conn.ReportSwitch.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.ReportSwitch.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
