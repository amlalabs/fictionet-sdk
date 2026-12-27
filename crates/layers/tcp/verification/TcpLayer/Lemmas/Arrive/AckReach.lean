import RfcFormTcpReading
import TcpLayer.Effect.Arrive.ArriveAckWith

/-! # The ACK check's reach, spec and row

`rfc/tcp`'s fifth check accepts an ACK down to SND.UNA less `ackReach`
(MAX.SND.WND, capped at the octets acknowledged after our SYN once the SYN
is acknowledged, `boundAckByAcknowledged`). The row's ACK check accepts one
down to `TcpEffect.ackLow`. `ackReach_eq` says the two agree for the layer's
configuration (`tcpLocalConfigOf`) when the log's send state matches the row
(MAX.SND.WND, whether our SYN is acknowledged, and the octets acknowledged
after it). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerAckReach

variable {B E : Type}

/-- The layer's reach is SND.UNA less the row's low edge. -/
theorem ackReach_eq (rb : Usize) (key : Std.Array U8 32#usize) (a : Agreed) (p : List Event)
    (row : conn.Conn B E)
    (maxWnd : (sndState a p).maxWnd = row.incarnation.send.max_window.val)
    (synAcked : (sndState a p).synAcked =
      decide (row.incarnation.send.iss.val < row.incarnation.send.una.val))
    (acked : row.incarnation.send.iss.val < row.incarnation.send.una.val →
      ackedStreamOffset a p = row.incarnation.send.una.val - (row.incarnation.send.iss.val + 1))
    (window_le_una : row.incarnation.send.max_window.val ≤ row.incarnation.send.una.val) :
    ackReach (tcpLocalConfigOf rb deviceMtu key) a p =
      row.incarnation.send.una.val - TcpEffect.ackLow row := by
  unfold ackReach
  simp only [tcpLocalConfigOf, Option.getD_none, Bool.true_and, maxWnd, synAcked]
  by_cases h : row.incarnation.send.iss.val < row.incarnation.send.una.val
  · rw [TcpEffect.ackLow_of_acked row h, acked h]
    simp only [h, decide_true, ↓reduceIte, Nat.min_def, Nat.max_def]
    split <;> split <;> omega
  · rw [TcpEffect.ackLow_of_unacked row h]
    simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    omega

end TcpLayerAckReach
