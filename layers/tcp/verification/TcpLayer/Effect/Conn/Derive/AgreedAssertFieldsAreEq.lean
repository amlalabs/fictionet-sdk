import FictionetLayerTcp.Groups.conn_Agreed_Insts_CoreCmpEq_assert_fields_are_eq

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- The derived equality assertion leaves no result to update. -/
theorem conn.Agreed.assert_fields_are_eq_eq (value : conn.Agreed) :
    conn.Agreed.Insts.CoreCmpEq.assert_fields_are_eq value = ok () := by
  unfold conn.Agreed.Insts.CoreCmpEq.assert_fields_are_eq
  rfl

end fictionet_layer_tcp
