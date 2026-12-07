import FictionetLayerTcp.Groups.icmp_Conn_sent_unacknowledged

/-! # `Conn::sent_unacknowledged`, the one place proofs read it

`sent_unacknowledged` lifts a quoted 32-bit sequence number around `SND.UNA`
and checks whether it falls in the half-open sent-but-unacknowledged interval
`[SND.UNA, SND.MAX)` (RFC 5927 section 4.1).

`sent_unacknowledged_eq` is the only proof that unfolds
`icmp.Conn.sent_unacknowledged`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `Conn::sent_unacknowledged` lifts `quotedSeq` at `SND.UNA` and tests the
half-open interval `[SND.UNA, SND.MAX)`. -/
theorem sent_unacknowledged_eq (self : conn.Conn B E) (quotedSeq : U32) :
    icmp.Conn.sent_unacknowledged iR iM eR eM self quotedSeq =
      (do
        let position ← seq.lift_seq self.incarnation.send.una quotedSeq
        ok ((position >= self.incarnation.send.una) &&
            (position < self.incarnation.send.max))) := rfl

end TcpEffect
