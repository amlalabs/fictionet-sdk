import FictionetLayerTcp.Groups.conn_Fin_Insts_CoreCmpEq_assert_fields_are_eq

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- The derived equality assertion leaves no result to update. -/
theorem conn.Fin.assert_fields_are_eq_eq (value : conn.Fin) :
    conn.Fin.Insts.CoreCmpEq.assert_fields_are_eq value = ok () := by
  unfold conn.Fin.Insts.CoreCmpEq.assert_fields_are_eq
  rfl

end fictionet_layer_tcp
