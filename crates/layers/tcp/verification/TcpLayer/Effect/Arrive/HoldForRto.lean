import FictionetLayerTcp.Groups.arrive_Conn_hold_for_rto
import TcpLayer.Effect.Arrive.HoldEnd
import TcpLayer.Effect.Conn.RtoMs

/-! # `Conn::hold_for_rto`, the one place proofs read it

`arrive.Conn.hold_for_rto self before` sets the end of the hold of an ECN-Echo
(RFC 3168 section 6.1.2) to one RTO after now (`rtoFromNow`), or to the end of
the hold of `before` when that is later (`holdEndFrom`), and answers the time
one RTO after now. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- One RTO after now. -/
def rtoFromNow (row : conn.Conn B E) : U64 :=
  core.num.U64.saturating_add row.now (rtoMs row)

/-- The effect lemma of `Conn::hold_for_rto`. -/
theorem hold_for_rto_eq (self : conn.Conn B E) (before : conn.EcnState) :
    arrive.Conn.hold_for_rto iR iM eR eM self before =
      ok (rtoFromNow self,
        { self with
          incarnation :=
            { self.incarnation with
              ecn :=
                { self.incarnation.ecn with
                  hold_end := holdEndFrom before (rtoFromNow self) } } }) := by
  unfold arrive.Conn.hold_for_rto rtoFromNow holdEndFrom
  simp only [rto_ms_eq, lift, bind_ok]
  cases before.timer_hold
  · rfl
  · simp only [max64_eq, bind_ok, ↓reduceIte]

end TcpEffect
