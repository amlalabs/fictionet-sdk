import FictionetLayerTcp.Groups.conn_Report

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- The derived equality assertion leaves no result to update. -/
theorem conn.Report.assert_fields_are_eq_eq (value : conn.Report) :
    conn.Report.Insts.CoreCmpEq.assert_fields_are_eq value = ok () := by
  unfold conn.Report.Insts.CoreCmpEq.assert_fields_are_eq
  rfl

end fictionet_layer_tcp
