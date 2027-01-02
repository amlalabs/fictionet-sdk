import StackProofs.Lemmas.StackMemory
import IpLayer.Lemmas.Wire

open Aeneas Aeneas.Std
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackDriven

variable {im : IpMemory}

abbrev ipMem (im : IpMemory) :=
  im.mem

/-- IP's memory, as the stack holds it, is slices. -/
theorem ipMem_laws : IpLayerWire.MemLaws (ipMem im) where
  law4 := Machines.Storage.sliceLawful_array _ _
  law6 := Machines.Storage.sliceLawful_array _ _
  lawR4 := Machines.Storage.sliceLawful_array _ _
  lawR6 := Machines.Storage.sliceLawful_array _ _
  lawSl := Machines.Storage.sliceLawful_array _ _
  lawRe := im.reassemblyLaw
  lawM := im.messagesLaw
  lawB := im.messageBytesLaw
  growsB := ⟨im.grows, rfl, im.answers⟩
  lawP4 := Machines.Storage.sliceLawful_array _ _
  lawP6 := Machines.Storage.sliceLawful_array _ _

end StackDriven
