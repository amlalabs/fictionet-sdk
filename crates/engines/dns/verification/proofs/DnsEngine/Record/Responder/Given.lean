import CoreProofs.Lemmas.StorageSliceVec
import DnsEngine.Record.Responder.Arena

/-! # The tables that a program gives are lawful arenas

A program gives the server and its rate limit arrays, vectors or slices that it lends. For any other type, whoever writes its `AsRef` and `AsMut`
has to see to it. -/

open Aeneas Aeneas.Std Result
open Machines.Storage

set_option autoImplicit false

namespace DnsResponderArena

/-- The law of a layer's storage is that of an arena. -/
private theorem lawful_of_slice {A T : Type} {r : core.convert.AsRef A (Slice T)} {m : core.convert.AsMut A (Slice T)} (law : SliceLawful r m) :
    Lawful r m := fun x =>
  have ⟨s, back, as_ref, as_mut, write_back⟩ := law x
  ⟨s, back, { as_mut, as_ref, write_back }⟩

theorem array_lawful (T : Type) (n : Usize) : Lawful (Array.Insts.CoreConvertAsRefSlice T n) (Array.Insts.CoreConvertAsMutSlice T n) :=
  lawful_of_slice (sliceLawful_array T n)

theorem vec_lawful (T : Type) : Lawful (alloc.vec.Vec.Insts.CoreConvertAsRefSlice T) (alloc.vec.Vec.Insts.CoreConvertAsMutSlice T) :=
  lawful_of_slice (sliceLawful_vec T)

/-- Of `&mut [T]`. -/
theorem mutSlice_lawful (T : Type) : Lawful (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice T))
    (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice T)) :=
  lawful_of_slice (sliceLawful_mutSlice T)

end DnsResponderArena
