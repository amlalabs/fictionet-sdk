module

public import FictionetProtoUdp.Groups.datagram_eq_v4
import all FictionetProtoUdp.Groups.datagram_eq_v4

/-! # `datagram::eq_v4`, the one place proofs read it

`eq_v4` compares two four-byte IPv4 addresses by reading each as a big-endian
32-bit integer.

`eq_v4_eq` gives its exact answer as `eqV4Value`. This is the only file that
unfolds `datagram.eq_v4`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- Whether two four-byte IPv4 addresses decode to the same 32-bit value. -/
def eqV4Value (a b : Std.Array U8 4#usize) : Bool :=
  decide (core.num.U32.from_be_bytes a = core.num.U32.from_be_bytes b)

/-- `datagram::eq_v4` returns `eqV4Value a b`. -/
theorem eq_v4_eq (a b : Std.Array U8 4#usize) :
    datagram.eq_v4 a b = ok (eqV4Value a b) := by
  unfold datagram.eq_v4 eqV4Value
  simp only [lift, bind_ok]

end ProtoUdpEffect
