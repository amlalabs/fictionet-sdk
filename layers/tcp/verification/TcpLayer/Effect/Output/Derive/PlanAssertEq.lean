module

public import FictionetLayerTcp.Groups.output_Plan_Insts_CoreCmpEq_assert_fields_are_eq

@[expose] public section

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- The derived equality assertion returns unit. -/
theorem output.Plan.assert_fields_are_eq_eq (value : output.Plan) :
    output.Plan.Insts.CoreCmpEq.assert_fields_are_eq value = ok () := by
  unfold output.Plan.Insts.CoreCmpEq.assert_fields_are_eq
  rfl

end fictionet_layer_tcp
