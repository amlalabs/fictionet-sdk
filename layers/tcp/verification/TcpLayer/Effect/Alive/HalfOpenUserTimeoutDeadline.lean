import FictionetLayerTcp.Groups.alive_Conn_half_open_user_timeout_deadline
import TcpLayer.Effect.Seq.Max64

/-! # `Conn::half_open_user_timeout_deadline`, the one place proofs read it

The user timeout of a listener's half-open connection: never (`FAR`) before
its SYN,ACK has been resent; after, the later of the timeout after
`outstanding_since` and the retransmission timer, so the resent SYN,ACK has
until that timer to be answered (`halfOpenUserTimeoutAt`). Nothing changes.
`half_open_user_timeout_deadline_eq` is the only proof that unfolds
`alive.Conn.half_open_user_timeout_deadline`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- When a listener's half-open connection's user timeout expires. -/
def halfOpenUserTimeoutAt (row : conn.Conn B E) : U64 :=
  if row.incarnation.retrans.retransmissions = 0#u8 then seq.FAR
  else greater (core.num.U64.saturating_add row.incarnation.outstanding_since row.settings.user_timeout_ms)
    row.incarnation.timers.retransmit

/-- The effect lemma of `Conn::half_open_user_timeout_deadline`. -/
theorem half_open_user_timeout_deadline_eq (row : conn.Conn B E) :
    alive.Conn.half_open_user_timeout_deadline iR iM eR eM row = ok (halfOpenUserTimeoutAt row) := by
  unfold alive.Conn.half_open_user_timeout_deadline halfOpenUserTimeoutAt
  split_ifs <;> simp only [lift, bind_ok, max64_eq]

end TcpEffect
