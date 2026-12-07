module

public import FictionetLayerTcp.Groups.output_Planned_Insts_CoreCloneClone_clone

@[expose] public section

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a planned returns the original value. -/
theorem output.Planned.clone_eq (value : output.Planned) :
    output.Planned.Insts.CoreCloneClone.clone value = ok value := by
  unfold output.Planned.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
