import TcpLayer.Inv.TopInv.TaggedList

/-! # The owed ring's places

The owed ring is read through its storage law: its `O` places are the
storage view's, the slice `as_ref` gives. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The owed ring's places: the slice `as_ref` gives is its storage view. -/
theorem owed_places (laws : TcpStorageLaws mem) (t : Ow) (p : Slice Owed)
    (hp : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref t = ok p) :
    p.length = ((owedLaw laws).view t).length := by
  rw [(owedLaw laws).as_ref t, ok.injEq] at hp
  rw [hp]

end StackWork.Tcp
