import RfcFormTcpReading
import TcpLayer.Effect.Arrive.ArriveAckWith

/-! # The ACK check's reach, spec and row

`rfc/tcp`'s fifth check accepts an ACK down to SND.UNA less `ackReach`
(MAX.SND.WND; past SYN-RECEIVED at most the octets acknowledged after our SYN,
`boundAckByAcknowledged`). The row's ACK check accepts one down to
`TcpEffect.ackLow`. `ackReach_eq` says the two agree past SYN-RECEIVED for the
layer's configuration (`tcpLocalConfigOf`) when the log's send state matches the
row (MAX.SND.WND and the octets acknowledged after our SYN). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerAckReach

variable {B E : Type}

/-- Past SYN-RECEIVED the layer's reach is SND.UNA less the row's low edge. -/
theorem ackReach_eq (rb : Usize) (key : Std.Array U8 32#usize) (a : Agreed) (p : List Event)
    (row : conn.Conn B E)
    (synchronized : phase a p = .synchronized) (state : row.incarnation.state ≠ .SynReceived)
    (maxWnd : (sndState a p).maxWnd = row.incarnation.send.max_window.val)
    (acked : ackedStreamOffset a p = row.incarnation.send.una.val - (row.incarnation.send.iss.val + 1))
    (window_le_una : row.incarnation.send.max_window.val ≤ row.incarnation.send.una.val) :
    ackReach (tcpLocalConfigOf rb deviceMtu key) a p =
      row.incarnation.send.una.val - TcpEffect.ackLow row := by
  unfold ackReach TcpEffect.ackLow
  simp only [tcpLocalConfigOf, Option.getD_none, Bool.true_and, synchronized, beq_self_eq_true, Bool.or_true,
    ↓reduceIte, maxWnd, acked, TcpEffect.isSynReceived_iff, state]
  split <;> omega

end TcpLayerAckReach
