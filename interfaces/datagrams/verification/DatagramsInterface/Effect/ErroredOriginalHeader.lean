import FictionetInterfaceDatagrams.Groups.ErroredSharedASliceU8_original_header
import DatagramsInterface.Effect.Within

/-! # `Errored.original_header`, the one place proofs read it

`ErroredSharedASliceU8.original_header self` computes `start.saturating_add 8`
and returns `within self.packet (start.saturating_add 8) upper`.

`errored_original_header_eq` states its exact slice result. This is the only
file that unfolds `ErroredSharedASliceU8.original_header`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- `Errored.original_header` always returns the quoted IP header slice. -/
theorem errored_original_header_eq (self : Errored (Slice U8)) :
    ErroredSharedASliceU8.original_header self =
      ok (withinSlice self.packet
        (core.num.Usize.saturating_add (UScalar.cast .Usize self.start) 8#usize)
        (UScalar.cast .Usize self.upper)) := by
  unfold ErroredSharedASliceU8.original_header
  simp only [lift, bind_ok]
  exact within_eq self.packet
    (core.num.Usize.saturating_add (UScalar.cast .Usize self.start) 8#usize)
    (UScalar.cast .Usize self.upper)

end DatagramsEffect
