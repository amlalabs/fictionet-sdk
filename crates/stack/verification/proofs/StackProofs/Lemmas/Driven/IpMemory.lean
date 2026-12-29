import StackProofs.Lemmas.StackMemory
import IpLayer.Lemmas.Wire

open Aeneas Aeneas.Std
open fictionet_stack

set_option autoImplicit false

namespace StackDriven

variable {R MB : Usize}

abbrev ipMem (R MB : Usize) :=
  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage16ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB

/-- **IP's arenas, as the stack holds them, are slices.** -/
theorem ipMem_laws : IpLayerWire.MemLaws (ipMem R MB) where
  law4 := Machines.Storage.sliceLawful_array _ _
  law6 := Machines.Storage.sliceLawful_array _ _
  lawR4 := Machines.Storage.sliceLawful_array _ _
  lawR6 := Machines.Storage.sliceLawful_array _ _
  lawSl := Machines.Storage.sliceLawful_array _ _
  lawRe := Machines.Storage.sliceLawful_array _ _
  lawM := Machines.Storage.sliceLawful_array _ _
  lawB := Machines.Storage.sliceLawful_array _ _
  lawP4 := Machines.Storage.sliceLawful_array _ _
  lawP6 := Machines.Storage.sliceLawful_array _ _

end StackDriven
