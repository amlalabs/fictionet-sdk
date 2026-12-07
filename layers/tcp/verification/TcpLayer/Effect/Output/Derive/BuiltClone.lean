module

public import FictionetLayerTcp.Groups.output_Built_Insts_CoreCloneClone_clone

@[expose] public section

open Aeneas Aeneas.Std Result

namespace fictionet_layer_tcp

/-- Cloning a built returns the original value. -/
theorem output.Built.clone_eq (value : output.Built) :
    output.Built.Insts.CoreCloneClone.clone value = ok value := by
  unfold output.Built.Insts.CoreCloneClone.clone
  rfl

end fictionet_layer_tcp
