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

/-- The slice `as_mut` lends has as many. -/
theorem owed_places_mut (laws : TcpStorageLaws mem) (t : Ow) (p : Slice Owed) (back : Slice Owed → Ow)
    (lent : mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut t = ok (p, back)) :
    p.length ≤ ((owedLaw laws).view t).length := by
  obtain ⟨_, _, read, again, -⟩ := laws.owed t
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj (again.symm.trans lent)
  exact (owed_places laws t _ read).le

end StackWork.Tcp
