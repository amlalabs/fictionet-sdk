import FictionetInterfaceDatagrams.Groups.ErroredSharedASliceU8_quoted
import DatagramsInterface.Effect.Within

/-! # `Errored.quoted`, the one place proofs read it

`ErroredSharedASliceU8.quoted self` casts `self.upper` and `self.end` to `Usize`
and returns `within self.packet upper end`.

`errored_quoted_eq` states its exact slice result. This is the only file that
unfolds `ErroredSharedASliceU8.quoted`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- `Errored.quoted` always returns `withinSlice self.packet upper end`. -/
theorem errored_quoted_eq (self : Errored (Slice U8)) :
    ErroredSharedASliceU8.quoted self =
      ok (withinSlice self.packet (UScalar.cast .Usize self.upper)
        (UScalar.cast .Usize self.end)) := by
  unfold ErroredSharedASliceU8.quoted
  simp only [lift, bind_ok]
  exact within_eq self.packet (UScalar.cast .Usize self.upper) (UScalar.cast .Usize self.end)

end DatagramsEffect
