import FictionetInterfaceDatagrams.Groups.ErroredSharedASliceU8_header
import DatagramsInterface.Effect.Within

/-! # `Errored.header`, the one place proofs read it

`ErroredSharedASliceU8.header self` casts `self.start` to `Usize` and returns
`within self.packet 0 start`.

`errored_header_eq` states its exact slice result. This is the only file that
unfolds `ErroredSharedASliceU8.header`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- `Errored.header` always returns `withinSlice self.packet 0 start`. -/
theorem errored_header_eq (self : Errored (Slice U8)) :
    ErroredSharedASliceU8.header self =
      ok (withinSlice self.packet 0#usize (UScalar.cast .Usize self.start)) := by
  unfold ErroredSharedASliceU8.header
  simp only [lift, bind_ok]
  exact within_eq self.packet 0#usize (UScalar.cast .Usize self.start)

end DatagramsEffect
