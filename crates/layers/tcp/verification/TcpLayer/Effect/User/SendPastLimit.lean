import FictionetLayerTcp

/-! # `Conn::send_past_limit`, the one place proofs read it

SEND is refused once SND.UNA plus the send queue's capacity, 4 and one ISN
cycle reaches `LIMIT`, so no sequence number the row could send runs past
the 64-bit space it counts in (each sum saturates).

`send_past_limit_eq` states the answer as `pastLimit` of the queue's
capacity. It is the only proof that unfolds `user.Conn.send_past_limit`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether SND.UNA plus `cap`, 4 and one ISN cycle reaches `LIMIT`. -/
def pastLimit (self : conn.Conn B E) (cap : Usize) : Bool :=
  core.num.U64.saturating_add
      (core.num.U64.saturating_add
        (core.num.U64.saturating_add self.incarnation.send.una (UScalar.cast .U64 cap)) 4#u64)
      seq.CYCLE >= seq.LIMIT

theorem send_past_limit_eq {self : conn.Conn B E} {cap : Usize}
    (capacity : ring.Ring.capacity iR iM self.send_buffer = ok cap) :
    user.Conn.send_past_limit iR iM eR eM self = ok (pastLimit self cap) := by
  unfold user.Conn.send_past_limit pastLimit
  simp only [capacity, lift, bind_ok]

end TcpEffect
