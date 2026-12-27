import CoreProofs.Lemmas.StorageSliceVec
import StackProofs.Lemmas.SameVec
import StackProofs.Top.Glue.PollRowsReadInjective

/-! # Heap vectors and borrowed slices that read alike are the same rows -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- Vectors read alike are one vector. -/
theorem vecRows_injective (α : Type) : RowsReadInjective (SameVec.vecRows α) :=
  rowsReadInjective_blanket (sliceLawful_vec _) fun a b _ one two => by
    cases a; cases b
    cases Library.ok_inj one
    cases Library.ok_inj two
    rfl

/-- Borrowed slices read alike are one slice. -/
theorem sliceRows_injective (α : Type) : RowsReadInjective (layer.Rows.Blanket
    (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice α))
    (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice α))) :=
  rowsReadInjective_blanket (sliceLawful_mutSlice _) fun _ _ _ one two =>
    (Library.ok_inj one).trans (Library.ok_inj two).symm

#print axioms vecRows_injective
#print axioms sliceRows_injective

end StackGlue.Poll
