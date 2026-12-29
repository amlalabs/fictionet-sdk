module

public import FictionetProtoUdp.Groups.datagram_is_v4_eq
public import ProtoUdp.Effect.EqV4
import all FictionetProtoUdp.Groups.datagram_is_v4_eq

/-! # `datagram::is_v4_eq`, the one place proofs read it

`is_v4_eq` compares an `Address` entry against a four-byte IPv4 target,
delegating to `eq_v4` for `V4` entries and returning `false` for `V6`.

`is_v4_eq_eq` gives its exact answer as `isV4EqValue`. This is the only file
that unfolds `datagram.is_v4_eq`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core.addresses fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- Whether `entry` is an IPv4 address equal to `target`. -/
def isV4EqValue (entry : Address) (target : Std.Array U8 4#usize) : Bool :=
  match entry with
  | .V4 addr => eqV4Value addr target
  | .V6 _ => false

/-- `datagram::is_v4_eq` returns `isV4EqValue entry target`. -/
theorem is_v4_eq_eq (entry : Address) (target : Std.Array U8 4#usize) :
    datagram.is_v4_eq entry target = ok (isV4EqValue entry target) := by
  unfold datagram.is_v4_eq isV4EqValue
  cases entry with
  | V4 addr => exact eq_v4_eq addr target
  | V6 _ => rfl

end ProtoUdpEffect
