module

public import FictionetLayerTcp.Groups.output_Plan_Insts_CoreCloneClone_clone

@[expose] public section

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a plan returns the original value. -/
theorem output.Plan.clone_eq (value : output.Plan) :
    output.Plan.Insts.CoreCloneClone.clone value = ok value := by
  unfold output.Plan.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
