module

public import FictionetProtoUdp.Groups.datagram_refuses_no_checksum
import all FictionetProtoUdp.Groups.datagram_refuses_no_checksum

/-! # `datagram::refuses_no_checksum`, the one place proofs read it

`refuses_no_checksum` returns `true` when receiving over IPv4 under
`NoChecksumPolicy::Refuse`, and `false` otherwise.

`refuses_no_checksum_eq` gives its exact answer as `refusesNoChecksumValue`.
This is the only file that unfolds `datagram.refuses_no_checksum`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- Whether `context` refuses IPv4 datagrams without a checksum. -/
def refusesNoChecksumValue (context : datagram.ReceiveContext) : Bool :=
  match context.addresses with
  | .V4 _ _ =>
    match context.no_checksum with
    | .Accept => false
    | .Refuse => true
  | .V6 _ _ => false

/-- `datagram::refuses_no_checksum` returns `refusesNoChecksumValue context`. -/
theorem refuses_no_checksum_eq (context : datagram.ReceiveContext) :
    datagram.refuses_no_checksum context = ok (refusesNoChecksumValue context) := by
  unfold datagram.refuses_no_checksum refusesNoChecksumValue
  cases context.addresses with
  | V4 _ _ => cases context.no_checksum <;> rfl
  | V6 _ _ => rfl

end ProtoUdpEffect
