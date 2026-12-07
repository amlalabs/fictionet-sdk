import FictionetInterfaceDatagrams.Groups.ErroredSharedASliceU8_message
import DatagramsInterface.Effect.Octet

/-! # `Errored.message`, the one place proofs read it

`ErroredSharedASliceU8.message self` reads six octets via `octet` at
`start`, `start.saturating_add 1`, and `start.saturating_add 4..7` to build
the `IcmpMessage` (type, code, and 4-byte rest field).

`errored_message_eq` states its exact result. This is the only file that
unfolds `ErroredSharedASliceU8.message`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- The `IcmpMessage` read from `self.packet` at `self.start`. -/
def erroredMessageOf (self : Errored (Slice U8)) : IcmpMessage :=
  let at_ := UScalar.cast .Usize self.start
  IcmpMessage.mk
    (self.packet.val.getD at_.val 0#u8)
    (self.packet.val.getD (core.num.Usize.saturating_add at_ 1#usize).val 0#u8)
    (Std.Array.make 4#usize
      [ self.packet.val.getD (core.num.Usize.saturating_add at_ 4#usize).val 0#u8
      , self.packet.val.getD (core.num.Usize.saturating_add at_ 5#usize).val 0#u8
      , self.packet.val.getD (core.num.Usize.saturating_add at_ 6#usize).val 0#u8
      , self.packet.val.getD (core.num.Usize.saturating_add at_ 7#usize).val 0#u8 ] (by simp))

/-- `Errored.message` always returns `erroredMessageOf self`. -/
theorem errored_message_eq (self : Errored (Slice U8)) :
    ErroredSharedASliceU8.message self = ok (erroredMessageOf self) := by
  unfold ErroredSharedASliceU8.message erroredMessageOf
  simp only [lift, bind_ok, octet_eq]

end DatagramsEffect
