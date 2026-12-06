import FictionetInterfaceDatagrams.Groups.ErroredSharedASliceU8_header_at

/-! # `Errored.header_at`, the one place proofs read it

`ErroredSharedASliceU8.header_at self` returns `8` when `self.start = 0`
(an embedded packet whose IP header follows the 8-byte ICMP header) and `0`
otherwise.

`errored_header_at_eq` states its exact result. This is the only file that
unfolds `ErroredSharedASliceU8.header_at`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- The byte offset of the IP header in `self.packet`. -/
def erroredHeaderAt (self : Errored (Slice U8)) : Usize :=
  if self.start = 0#u32 then 8#usize else 0#usize

/-- `Errored.header_at` always returns `erroredHeaderAt self`. -/
theorem errored_header_at_eq (self : Errored (Slice U8)) :
    ErroredSharedASliceU8.header_at self = ok (erroredHeaderAt self) := by
  unfold ErroredSharedASliceU8.header_at erroredHeaderAt
  by_cases h : self.start = 0#u32 <;> simp only [h, ↓reduceIte]

end DatagramsEffect
