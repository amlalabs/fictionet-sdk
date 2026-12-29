import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinNormalPull
import StackProofs.Lemmas.StandardMessages

/-! # The poll that takes the last ACK under a live handle

The server's row is CLOSED by the ACK. The poll takes the one report of it and sends nothing. The
entry stays named, so there is nothing to sweep, and the row keeps what its application has not read. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages
private abbrev udpSockMem := vecUdpSocketsMemory .Off

/-- The sockets after the last ACK, its report, and a poll that found nothing to send. -/
def loopbackLastAckPolledSockets (ss : AppVecSockets) (closed receiver : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (flows : Array (Array U32 4#usize) 256#usize) : AppVecSockets :=
  let host : AppVecTcpHost := { ss.tcp.host with
    rows := loopbackTcpRowsOf (loopbackNormalReportDrainedRow closed) (loopbackPureAckSentRow receiver) extra
    reports_owed := false
    flows }
  { ss with
    tcp := { ss.tcp with
      host, due_at := 0#u64, now := 0#u64, input := false, touched := false, called := false, reported := false }
    arrived_changed := false
    udp_quiet := true }

theorem bare_ip_loopback_tcp_last_ack_poll
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {server receiver : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (fourth : LoopbackTcpFourthClosePoll ifc ss packet server receiver extra)
    (closed : LoopbackTcpRow) (flows : Array (Array U32 4#usize) 256#usize)
    (entry : sockets.TcpEntry) (entryAt : fourth.socketsAfter.tcp.entries.val[0]? = some entry)
    (report : LoopbackSoleNormalReport closed)
    (closedWake : 0#u64 < closed.incarnation.timers.wake) (closedOwes : closed.owes = false)
    (clientReports : receiver.reports.pending = false) (clientWake : 0#u64 < receiver.incarnation.timers.wake)
    (spareQuiet : ∀ row, extra = some row →
      row.reports.pending = false ∧ 0#u64 < row.incarnation.timers.wake ∧ row.owes = false)
    (pending : fourth.socketsAfter.tcp.pending = false)
    (udpErr : fourth.socketsAfter.udp.udp.send_error = none) (udpCount : fourth.socketsAfter.udp.count = 0#usize)
    (receive : let host : AppVecTcpHost := { fourth.socketsAfter.tcp.host with
        rows := loopbackTcpRowsOf closed (loopbackPureAckSentRow receiver) extra
        reports_owed := true
        flows }
      iface.ingress.InterfaceOf.receive_frames true false lm.mem bareIpLoopbackDevice vecTcpSocketsMemory
        udpSockMem fourth.ifcAfter loopbackZeroInstant ⟨[fourth.frame], none⟩ (tableClocked fourth.socketsAfter 0#u64) =
        ok (true, fourth.ifcAfter, ⟨[], none⟩, loopbackPeerFinReceivedSockets fourth.socketsAfter host)) :
    iface.InterfaceOf.poll lm.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      fourth.ifcAfter loopbackZeroInstant ⟨[fourth.frame], none⟩ fourth.socketsAfter =
        ok (.SocketStateChanged, fourth.ifcAfter, ⟨[], none⟩,
          loopbackLastAckPolledSockets fourth.socketsAfter closed receiver extra flows) := by
  have pull := (bare_ip_loopback_tcp_last_ack_pull fourth closed flows entry entryAt fourth.hostClock
    report clientReports (fun row found => (spareQuiet row found).1) udpErr udpCount receive).2.1
  let client := loopbackPureAckSentRow receiver
  let host : AppVecTcpHost := { fourth.socketsAfter.tcp.host with
    rows := loopbackTcpRowsOf closed client extra, reports_owed := true, flows }
  let received := loopbackPeerFinReceivedSockets fourth.socketsAfter host
  let pulled := loopbackNormalReportPulledSockets received closed client extra
  let drained := loopbackNormalReportDrainedRow closed
  let post := pulled.tcp.host
  have atZero : post.rows.slice.val[(0#usize).val]? = some drained := by cases extra <;> rfl
  have atOne : post.rows.slice.val[(1#usize).val]? = some client := by cases extra <;> rfl
  have quietServer := loopback_tcp_row_prepare_quiet_at post drained 0#usize atZero
    (loopback_restore_tcp_row post.rows 0#usize drained atZero) fourth.hostClock closedWake closedOwes
  have quietClient := loopback_tcp_row_prepare_quiet_at post client 1#usize atOne
    (loopback_restore_tcp_row post.rows 1#usize client atOne) fourth.hostClock clientWake rfl
  have quietSpare : extra.isSome = true → Tcp.offer vecTcpMemory post 2#usize 0#u64 = ok (none, post) := by
    cases extra with
    | none => intro present; cases present
    | some row =>
      intro _
      have atTwo : post.rows.slice.val[(2#usize).val]? = some row := rfl
      exact loopback_tcp_row_prepare_quiet_at post row 2#usize atTwo
        (loopback_restore_tcp_row post.rows 2#usize row atTwo) fourth.hostClock
        (spareQuiet row rfl).2.1 (spareQuiet row rfl).2.2
  have prepare := loopback_echo_prepare_after_client post drained client extra rfl fourth.owed fourth.deferred
    fourth.hostTurn fourth.prepared quietServer quietSpare quietClient
  let beforeFinish : AppVecSockets := { pulled with tcp := { pulled.tcp with
    now := 0#u64, input := false, touched := true } }
  have finish := finish_egress_poll_no_pending beforeFinish rfl fourth.room pending
  have quiet := bare_ip_loopback_egress_quiet_multi fourth.ifcAfter pulled _ _ fourth.quiet rfl rfl rfl prepare finish
  have prePull : iface.InterfaceOf.pull_phase lm.mem vecTcpSocketsMemory udpSockMem fourth.ifcAfter
      (tableClocked fourth.socketsAfter 0#u64) =
      ok (true, fourth.ifcAfter, tableClocked fourth.socketsAfter 0#u64) := by
    have hEq : { tableClocked fourth.socketsAfter 0#u64 with udp_quiet := true } =
        tableClocked fourth.socketsAfter 0#u64 :=
      (show ∀ s : AppVecSockets, s.udp_quiet = true → { s with udp_quiet := true } = s from
        fun s h => by cases s; dsimp only at h; subst h; rfl) (tableClocked fourth.socketsAfter 0#u64) fourth.udpQuiet
    have h := bare_ip_loopback_pull_phase_quiet fourth.ifcAfter (tableClocked fourth.socketsAfter 0#u64) fourth.quiet
      fourth.reports udpErr udpCount
    rwa [hEq] at h
  exact bare_ip_loopback_poll_synced fourth.ifcAfter fourth.ifcAfter fourth.ifcAfter fourth.ifcAfter
    ⟨[fourth.frame], none⟩ ⟨[], none⟩ ⟨[], none⟩ fourth.socketsAfter _ received pulled _
    true true .SocketStateChanged fourth.quiet fourth.now fourth.changed fourth.config fourth.hostMicros prePull
        receive pull quiet

#print axioms bare_ip_loopback_tcp_last_ack_poll

end StackGlue.Poll
