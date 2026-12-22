module

public import FictionetProtoUdp.Groups.datagram_reject
import all FictionetProtoUdp.Groups.datagram_reject

/-! # `datagram::reject`, the one place proofs read it

`reject` builds a `ReceiveOutcome::Reject` with `logged = false` and the given
error and `zero_checksum_logged` flag.

`reject_eq` gives its exact answer as `rejectValue`. This is the only file that
unfolds `datagram.reject`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- The rejection outcome `datagram::reject` returns. -/
def rejectValue (error : datagram.ReceiveError) (zero_checksum_logged : Bool) :
    datagram.ReceiveOutcome :=
  datagram.ReceiveOutcome.Reject (datagram.Rejection.mk error false zero_checksum_logged)

/-- `datagram::reject` returns `rejectValue error zero_checksum_logged`. -/
theorem reject_eq (error : datagram.ReceiveError) (zero_checksum_logged : Bool) :
    datagram.reject error zero_checksum_logged = ok (rejectValue error zero_checksum_logged) := by
  unfold datagram.reject rejectValue
  rfl

end ProtoUdpEffect
