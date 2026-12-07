import FictionetLayerTcp.Groups.conn_IcmpReport_Insts_CoreCloneClone_clone

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a IcmpReport value preserves it. -/
theorem conn.IcmpReport.clone_eq (value : conn.IcmpReport) :
    conn.IcmpReport.Insts.CoreCloneClone.clone value = ok value := by
  unfold conn.IcmpReport.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
