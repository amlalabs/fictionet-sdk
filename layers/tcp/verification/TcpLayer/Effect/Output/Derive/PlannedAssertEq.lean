module

public import FictionetLayerTcp.Groups.output_Planned_Insts_CoreCmpEq_assert_fields_are_eq

@[expose] public section

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- The derived equality assertion returns unit. -/
theorem output.Planned.assert_fields_are_eq_eq (value : output.Planned) :
    output.Planned.Insts.CoreCmpEq.assert_fields_are_eq value = ok () := by
  unfold output.Planned.Insts.CoreCmpEq.assert_fields_are_eq
  rfl

end fictionet_layer_tcp
