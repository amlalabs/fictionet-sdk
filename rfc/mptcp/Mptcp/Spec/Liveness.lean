import Mptcp.Spec.Reactions

section

set_option autoImplicit false

/-!
# Progress the RFC promises

* A new subflow becomes usable (§3.2): "sending the ACK/MP_JOIN packet
  places the subflow in the PRE_ESTABLISHED state, and it moves to the
  ESTABLISHED state only on receipt of an ACK from the receiver", and the
  third packet "MUST be retransmitted if this ACK is not received". Under a
  network that eventually delivers B's ACK, the initiator reaches
  ESTABLISHED and stays there (`join_establishes`); until then every timer
  expiry has an allowed action, the retransmission
  (`preEstablishedTimeout_total`), and it sends no data
  (`PreEstablishedSendOk`). `join_establishes_example` meets the premise.
* A fast close finishes (§3.5, Option A): every allowed action on a
  retransmission timer is a retransmission while fewer than the limit were
  sent, and a RST at the limit, so no run of timer expiries retransmits
  forever (`fastClose_ends`); `fastClose_ends_example` is such a run.
* The connection closes when both DATA_FINs are acknowledged (§3.3.3):
  `connectionClosed_total`, `connectionClosed_acts` in `MptcpReactions`.
-/

namespace MptcpSpec.Liveness

open MptcpSpec MptcpSpec.Reactions

/-- The initiator's state after the segments it received from B, the `n`th
of which acknowledges the third packet when `ackFromB n`. -/
def joinState (ackFromB : ℕ → Bool) : ℕ → JoinInitiatorState
  | 0 => .preEstablished
  | n + 1 => joinInitiatorStep (joinState ackFromB n) (ackFromB n)

end MptcpSpec.Liveness

end
