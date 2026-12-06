import FictionetInterfaceDatagrams.Groups.ErroredSharedASliceU8_bytes
import DatagramsInterface.Effect.Within

/-! # `Errored.bytes`, the one place proofs read it

`ErroredSharedASliceU8.bytes self` casts `self.start` and `self.end` to `Usize`
and returns `within self.packet start end`.

`errored_bytes_eq` states its exact slice result. This is the only file that
unfolds `ErroredSharedASliceU8.bytes`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- `Errored.bytes` always returns `withinSlice self.packet start end`. -/
theorem errored_bytes_eq (self : Errored (Slice U8)) :
    ErroredSharedASliceU8.bytes self =
      ok (withinSlice self.packet (UScalar.cast .Usize self.start)
        (UScalar.cast .Usize self.end)) := by
  unfold ErroredSharedASliceU8.bytes
  simp only [lift, bind_ok]
  exact within_eq self.packet (UScalar.cast .Usize self.start) (UScalar.cast .Usize self.end)

end DatagramsEffect
