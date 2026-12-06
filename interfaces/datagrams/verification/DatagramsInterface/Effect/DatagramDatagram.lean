import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_datagram
import DatagramsInterface.Effect.Within

/-! # `Datagram.datagram`, the one place proofs read it

`DatagramSharedASliceU8.datagram self` casts `self.start` and `self.end` to
`Usize` and returns `within self.packet start end`.

`datagram_datagram_eq` states its exact slice result. This is the only file
that unfolds `DatagramSharedASliceU8.datagram`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- `Datagram.datagram` always returns `withinSlice self.packet start end`. -/
theorem datagram_datagram_eq (self : Datagram (Slice U8)) :
    DatagramSharedASliceU8.datagram self =
      ok (withinSlice self.packet (UScalar.cast .Usize self.start)
        (UScalar.cast .Usize self.end)) := by
  unfold DatagramSharedASliceU8.datagram
  simp only [lift, bind_ok]
  exact within_eq self.packet (UScalar.cast .Usize self.start) (UScalar.cast .Usize self.end)

end DatagramsEffect
