import FictionetLayerTcp.Groups.conn_Conn_set_r2
import TcpLayer.Effect.Arrive.CheckRetransR1R2

/-! # `Conn::set_r2`, the one place proofs read it

Sets the R2 retransmission threshold in milliseconds (`FAR` for infinity;
RFC 9293 section 3.8.3, MUST-21). A resend the old threshold stopped at the
row's clock and the new one allows is owed again.

`set_r2_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.Conn.set_r2`; every other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result
open TcpEffect (resendAllowed check_retrans_r1_r2_eq)

set_option autoImplicit false

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::set_r2`. -/
theorem conn.Conn.set_r2_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (ms : U64) :
    conn.Conn.set_r2 iR iM eR eM self ms =
      ok { self with
        settings.r2_ms := ms,
        owes := self.owes || (!resendAllowed self self.now &&
          resendAllowed { self with settings.r2_ms := ms } self.now) } := by
  unfold conn.Conn.set_r2
  simp only [check_retrans_r1_r2_eq, bind_ok]
  cases resendAllowed self self.now <;>
    cases resendAllowed { self with settings.r2_ms := ms } self.now <;> simp

end fictionet_layer_tcp
