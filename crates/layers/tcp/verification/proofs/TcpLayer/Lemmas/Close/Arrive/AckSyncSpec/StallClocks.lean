import TcpLayer.Effect.Alive.ZwpAcked
import TcpLayer.Effect.Arrive.TakeWindow

/-! # The two clocks of a stall over an ACK

`una_since` is the origin of the user timeout, `retry_since` that of the ordinary retransmissions. The steps
of the ACK check keep each of them or restart it, one without the other: `zwp_acked` leaves `una_since`
with nothing unacknowledged, and `take_window` restarts `una_since` alone in a window closed with nothing in flight. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopCloseArriveAckSyncSpec

/-- Each clock is the old one or `now`. -/
def StallClocks (now : U64) (before after : conn.RetransLimits) : Prop :=
  (after.una_since = before.una_since ∨ after.una_since = now) ∧
    (after.retry_since = before.retry_since ∨ after.retry_since = now)

theorem StallClocks.refl (now : U64) (limits : conn.RetransLimits) : StallClocks now limits limits :=
  ⟨.inl rfl, .inl rfl⟩

theorem StallClocks.trans {now : U64} {before mid after : conn.RetransLimits}
    (first : StallClocks now before mid) (second : StallClocks now mid after) : StallClocks now before after :=
  ⟨second.1.elim (fun kept => first.1.imp kept.trans kept.trans) .inr,
    second.2.elim (fun kept => first.2.imp kept.trans kept.trans) .inr⟩

theorem StallClocks.of_closed {B E : Type} (una ack : U64) (before taken : conn.Conn B E) :
    StallClocks taken.now taken.incarnation.retrans
      (TcpEffect.closedSince una ack before taken).incarnation.retrans :=
  ⟨(ite_eq_or_eq _ _ _).symm, .inl rfl⟩

theorem StallClocks.of_zwp {B E : Type} (row : conn.Conn B E) :
    StallClocks row.now row.incarnation.retrans
      (TcpEffect.zwpAckedAfterSyn row).incarnation.retrans :=
  ⟨(ite_eq_or_eq _ _ _).symm, .inr rfl⟩

end TcpLayerTopCloseArriveAckSyncSpec
