module

public import FictionetProtoUdp.Groups.datagram_transmitted
import all FictionetProtoUdp.Groups.datagram_transmitted

/-! # `datagram::transmitted`, the one place proofs read it

`transmitted` maps a computed checksum of zero to `0xffff` per RFC 768 and
leaves every nonzero checksum unchanged.

`transmitted_eq` gives its exact answer as `transmittedValue`. This is the only
file that unfolds `datagram.transmitted`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- The transmitted 16-bit checksum field for a computed checksum. -/
def transmittedValue (computed : Std.U16) : Std.U16 :=
  if computed = 0#u16 then 65535#u16 else computed

/-- `datagram::transmitted` returns `transmittedValue computed`. -/
theorem transmitted_eq (computed : Std.U16) :
    datagram.transmitted computed = ok (transmittedValue computed) := by
  unfold datagram.transmitted transmittedValue
  split <;> rfl

end ProtoUdpEffect
