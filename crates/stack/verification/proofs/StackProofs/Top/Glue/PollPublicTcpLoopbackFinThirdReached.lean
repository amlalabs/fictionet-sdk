import StackProofs.Top.Glue.PollPublicTcpLoopbackFinAckIngress
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinAckQuiet
import StackProofs.Lemmas.StandardMessages

/-! # Native scheduling of the reverse FIN after the first ACK's writeback -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)
private abbrev udpSockMem := vecUdpSocketsMemory .Off

/-- The real first pass clears the owed marker in the acknowledged client
row, then proceeds with the preserved server and listener. -/
theorem loopback_fin_ack_prepare_normalize (host : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64) (owes : client.owes = true)
    (owedLen : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8) (turn : host.turn = 1#usize)
    (fields : LoopbackFinWaitTwoQuietFields client) :
    let quietClient : LoopbackTcpRow := { client with owes := false }
    let quietHost : AppVecTcpHost := { host with rows := loopbackTcpRowsOf server quietClient extra }
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host 0#u64 =
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory quietHost 0#u64 := by
  let quietClient : LoopbackTcpRow := { client with owes := false }
  let quietHost : AppVecTcpHost := { host with rows := loopbackTcpRowsOf server quietClient extra }
  have quietAt : quietHost.rows.slice.val[(1#usize).val]? = some quietClient := by cases extra <;> rfl
  have quiet := loopback_tcp_row_prepare_quiet_at quietHost quietClient 1#usize quietAt
    (loopback_restore_tcp_row quietHost.rows 1#usize quietClient quietAt) clock fields.wake rfl
  have skip := loopback_native_fin_wait_two_skip host server client extra rows clock owes fields
  exact loopback_prepare_with_client_skip host quietHost server client quietClient extra rows rfl
    owedLen owedLen deferred deferred turn turn skip quiet

/-- Compose the exact public ACK receipt's reached host with the native scan
and the actual third close poll. The quiet fields are read on the client
returned by that receive and the reverse FIN fields are read on the queued
accepted server. -/
theorem bare_ip_loopback_tcp_third_close_poll_after_client_ack
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {receiver client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (second : LoopbackTcpSecondClosePoll ifc ss packet receiver client extra)
    (handle : sockets.TcpHandle) (entry : sockets.TcpEntry)
    (entryAt : second.socketsAfter.tcp.entries.val[0]? = some entry)
    (lookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory second.socketsAfter.tcp handle = ok (.Ok 0#usize))
    (state : (loopbackPureAckSentRow receiver).incarnation.state = .CloseWait)
    (owned : (loopbackPureAckSentRow receiver).orphaned = false)
    (noFin : (loopbackPureAckSentRow receiver).incarnation.send.fin = .None)
    (noReports : (loopbackPureAckSentRow receiver).reports.pending = false)
    (ready : LoopbackReverseFinReady (loopbackServerCloseRow (loopbackPureAckSentRow receiver)))
    (clock : second.socketsAfter.tcp.host.clock = 0#u64) (tcpNow : second.socketsAfter.tcp.now = 0#u64)
    (after : LoopbackTcpRow) (receivedHost : AppVecTcpHost)
    (receive :
      let closed := loopbackServerCloseSockets second.socketsAfter (loopbackPureAckSentRow receiver) client extra entry
      iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
        second.ifcAfter loopbackZeroInstant ⟨[second.frame], none⟩ (tableClocked closed 0#u64) =
          ok (true, second.ifcAfter, ⟨[], none⟩, loopbackPeerFinReceivedSockets closed receivedHost))
    (rows : receivedHost.rows =
      loopbackTcpRowsOf (loopbackServerCloseRow (loopbackPureAckSentRow receiver)) { after with owes := true } extra)
    (receiveClock : receivedHost.clock = 0#u64) (turn : receivedHost.turn = 1#usize)
    (owed : receivedHost.owed_len = 0#usize) (deferred : receivedHost.deferred_mask = 0#u8)
    (reports : receivedHost.reports_owed = false)
    (clientFields : LoopbackFinWaitTwoQuietFields { after with owes := true })
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false)
    (retrans : (loopbackPureAckSentRow receiver).incarnation.timers.retransmit = seq.FAR)
    (timeWait : 0#u64 < (loopbackPureAckSentRow receiver).incarnation.timers.time_wait)
    (idleTimer : 0#u64 < (loopbackPureAckSentRow receiver).incarnation.timers.idle)
    (rto : 0#u64 < rtoMs (loopbackServerCloseRow (loopbackPureAckSentRow receiver)))
    (pending : second.socketsAfter.tcp.pending = false) (room : second.socketsAfter.tcp.room_given = false)
    (now : second.ifcAfter.now = loopbackZeroInstant) (unchanged : second.ifcAfter.changed = false)
    (synced : second.socketsAfter.config_gen = second.ifcAfter.stack.config_gen)
    (udpErr : second.socketsAfter.udp.udp.send_error = none) (udpCount : second.socketsAfter.udp.count = 0#usize) :
    Nonempty (LoopbackTcpThirdClosePoll second.ifcAfter second.socketsAfter second.frame
      handle (loopbackPureAckSentRow receiver) { after with owes := false } extra) := by
  let queued := loopbackServerCloseRow (loopbackPureAckSentRow receiver)
  let quiet : AppVecTcpHost := { receivedHost with rows := loopbackTcpRowsOf queued { after with owes := false } extra }
  have prep := loopback_fin_ack_prepare_normalize receivedHost queued { after with owes := true } extra rows
    receiveClock rfl owed deferred turn clientFields
  exact bare_ip_loopback_tcp_third_close_poll_with_prepare second handle entry entryAt lookup state owned
    noFin noReports ready clock tcpNow receivedHost { after with owes := false } receive quiet prep rfl receiveClock
    turn owed deferred reports reports clientFields.wake rfl spareQuiet retrans timeWait idleTimer rto pending room now
    unchanged synced udpErr udpCount

#print axioms loopback_fin_ack_prepare_normalize
#print axioms bare_ip_loopback_tcp_third_close_poll_after_client_ack

end StackGlue.Poll
