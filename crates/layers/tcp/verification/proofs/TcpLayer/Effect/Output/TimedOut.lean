import TcpLayer.Effect.Output.RetransmitTimeout

/-! # The row after a timeout of the probes' timer is counted

`Conn::probe_timeout` counts no timeout while the retransmission timer counts for what the link put off. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerRetransmitTimeout (advised)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} {row : conn.Conn B E}

/-- The timeout of the probes' timer counts: nothing was put off by the link. -/
def probeCounts (row : conn.Conn B E) : Bool :=
  match row.incarnation.retrans.first_handoff with
  | .None => true
  | .Deferred => false

theorem probeCounts_iff : probeCounts row = true ↔ row.incarnation.retrans.first_handoff = .None := by
  unfold probeCounts
  cases row.incarnation.retrans.first_handoff <;> simp

/-- The row with the timeout counted, if it counts. -/
def timedOut (row : conn.Conn B E) : conn.Conn B E :=
  let counted := if probeCounts row then advised row else row
  { row with
    incarnation.cold_mask := counted.incarnation.cold_mask
    incarnation.retrans.retransmissions := counted.incarnation.retrans.retransmissions
    incarnation.retrans.r1_advised := counted.incarnation.retrans.r1_advised
    incarnation.retrans.negative_advice_owed := counted.incarnation.retrans.negative_advice_owed
    reports := counted.reports }

theorem timedOut_put_off (put : row.incarnation.retrans.first_handoff = .Deferred) : timedOut row = row := by
  unfold timedOut
  rw [show probeCounts row = false by rw [probeCounts, put]]
  rfl

theorem timedOut_counted (none_ : row.incarnation.retrans.first_handoff = .None) : timedOut row = advised row := by
  unfold timedOut
  rw [probeCounts_iff.mpr none_]
  rfl

theorem timedOut_eq (row : conn.Conn B E) : timedOut row = row ∨ timedOut row = advised row := by
  cases handoff : row.incarnation.retrans.first_handoff with
  | None => exact .inr (timedOut_counted handoff)
  | Deferred => exact .inl (timedOut_put_off handoff)

/-- Counting a timeout marks no bit but `COLD_RX`. -/
theorem timedOut_bit (row : conn.Conn B E) (bit : U8) (other : conn.COLD_RX.val &&& bit.val = 0) :
    (timedOut row).incarnation.cold_mask.val &&& bit.val = row.incarnation.cold_mask.val &&& bit.val := by
  rcases timedOut_eq row with same | same <;> rw [same]
  exact TcpLayerRetransmitTimeout.advised_bit row bit other

end TcpEffect
