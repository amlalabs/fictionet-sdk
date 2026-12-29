import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinNormalPull
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinServerRelease
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinTerminalReuse
import StackProofs.Lemmas.StandardMessages

/-! The final ACK, native close report and actual public terminal sweep. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages
private abbrev udpSockMem := vecUdpSocketsMemory .Off

/-- Read the actual normal-close report and finish the fifth public poll.
The later public allocation consumes exactly the returned settled sockets. -/
theorem bare_ip_loopback_tcp_released_final_pull_poll_and_reuse
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {server receiver : LoopbackTcpRow} {spare : Option (LoopbackTcpRow × sockets.TcpEntry)}
    (fourth : LoopbackTcpFourthClosePoll ifc ss packet server receiver (spare.map Prod.fst))
    (closed : LoopbackTcpRow) (flows : _)
    (old client : sockets.TcpHandle) (entry clientEntry : sockets.TcpEntry)
    (entries : fourth.socketsAfter.tcp.entries.val =
      loopbackEntriesList (loopbackServerLeavingEntry entry) clientEntry (spare.map Prod.snd))
    (count : fourth.socketsAfter.tcp.count.val = 1 + spare.toList.length)
    (pending : fourth.socketsAfter.tcp.pending = true)
    (room : fourth.socketsAfter.tcp.room_given = false)
    (oldTagNonzero : old.tag ≠ 0#u64) (oldSlot : old.row = 0#u32)
    (generationFits : entry.generation < core.num.U32.MAX)
    (oldTag : sockets.tag_of fourth.socketsAfter.tcp.set entry.generation = ok old.tag)
    (clientNamed : clientEntry.state = .Named) (clientSlot : client.row = 1#u32)
    (clientTag : client.tag = clientEntry.tag)
    (spareKept : ∀ e, spare.map Prod.snd = some e → e.state ≠ .Leaving)
    (clock : fourth.socketsAfter.tcp.host.clock = 0#u64)
    (owed : fourth.socketsAfter.tcp.host.owed_len = 0#usize)
    (deferred : fourth.socketsAfter.tcp.host.deferred_mask = 0#u8)
    (prepared : fourth.socketsAfter.tcp.host.prepared = .Nothing)
    (now : fourth.ifcAfter.now = loopbackZeroInstant) (changed : fourth.ifcAfter.changed = false)
    (config : fourth.socketsAfter.config_gen = fourth.ifcAfter.stack.config_gen)
    (report : LoopbackSoleNormalReport closed)
    (closedState : closed.incarnation.state = .Closed) (closedReset : closed.reset = .None)
    (closedWake : 0#u64 < closed.incarnation.timers.wake) (closedOwes : closed.owes = false)
    (clientQuiet : (loopbackPureAckSentRow receiver).reports.pending = false ∧
      0#u64 < (loopbackPureAckSentRow receiver).incarnation.timers.wake)
    (spareQuiet : ∀ row, spare.map Prod.fst = some row →
      row.reports.pending = false ∧ 0#u64 < row.incarnation.timers.wake ∧ row.owes = false)
    (udpErr : fourth.socketsAfter.udp.udp.send_error = none)
    (udpCount : fourth.socketsAfter.udp.count = 0#usize)
    (receive : let host : AppVecTcpHost := { fourth.socketsAfter.tcp.host with
        rows := loopbackTcpRowsOf closed (loopbackPureAckSentRow receiver) (spare.map Prod.fst)
        reports_owed := true
        flows }
      iface.ingress.InterfaceOf.receive_frames true false lm.mem bareIpLoopbackDevice
        vecTcpSocketsMemory udpSockMem fourth.ifcAfter loopbackZeroInstant ⟨[fourth.frame], none⟩
        (tableClocked fourth.socketsAfter 0#u64) = ok (true, fourth.ifcAfter, ⟨[], none⟩,
          loopbackPeerFinReceivedSockets fourth.socketsAfter host)) :
    let clientRow := loopbackPureAckSentRow receiver
    let extra := spare.map Prod.fst
    let host : AppVecTcpHost := { fourth.socketsAfter.tcp.host with
      rows := loopbackTcpRowsOf closed clientRow extra, reports_owed := true, flows }
    let received := loopbackPeerFinReceivedSockets fourth.socketsAfter host
    let pulled := loopbackNormalReportPulledSockets received closed clientRow extra
    ∃ start : LoopbackTcpTerminalPreSweep (loopbackTerminalFinishInput pulled) old client spare,
      Nonempty (LoopbackTcpFifthCloseReuse fourth.ifcAfter fourth.socketsAfter pulled
        fourth.frame old client spare start) := by
  dsimp only
  let leaving := loopbackServerLeavingEntry entry
  have entryAt : fourth.socketsAfter.tcp.entries.val[0]? = some leaving := by
    rw [entries]
    cases spare <;> rfl
  have extraReports : ∀ row, spare.map Prod.fst = some row → row.reports.pending = false :=
    fun row found => (spareQuiet row found).1
  obtain ⟨arrive, pull, rows, reports, _, _, input, due, table, liveCount, pendingAfter, roomAfter, _, _⟩ :=
    bare_ip_loopback_tcp_last_ack_pull fourth closed flows leaving entryAt clock
      report clientQuiet.1 extraReports udpErr udpCount receive
  let clientRow := loopbackPureAckSentRow receiver
  let extra := spare.map Prod.fst
  let host : AppVecTcpHost := { fourth.socketsAfter.tcp.host with
    rows := loopbackTcpRowsOf closed clientRow extra, reports_owed := true, flows }
  let received := loopbackPeerFinReceivedSockets fourth.socketsAfter host
  let pulled := loopbackNormalReportPulledSockets received closed clientRow extra
  let drained := loopbackNormalReportDrainedRow closed
  let post := pulled.tcp.host
  have postRows : post.rows = loopbackTcpRowsOf drained clientRow extra := rows
  have atZero : post.rows.slice.val[(0#usize).val]? = some drained := by
    rw [postRows]
    cases extra <;> rfl
  have atOne : post.rows.slice.val[(1#usize).val]? = some clientRow := by
    rw [postRows]
    cases extra <;> rfl
  have quietServer := loopback_tcp_row_prepare_quiet_at post drained 0#usize atZero
    (loopback_restore_tcp_row post.rows 0#usize drained atZero) clock closedWake closedOwes
  have quietClient := loopback_tcp_row_prepare_quiet_at post clientRow 1#usize atOne
    (loopback_restore_tcp_row post.rows 1#usize clientRow atOne) clock clientQuiet.2 rfl
  have quietSpare : extra.isSome = true → Tcp.offer vecTcpMemory post 2#usize 0#u64 = ok (none, post) := by
    cases h : extra with
    | none => intro present; cases present
    | some row =>
      intro _
      have atTwo : post.rows.slice.val[(2#usize).val]? = some row := by rw [postRows, h]; rfl
      exact loopback_tcp_row_prepare_quiet_at post row 2#usize atTwo
        (loopback_restore_tcp_row post.rows 2#usize row atTwo) clock
        (spareQuiet row h).2.1 (spareQuiet row h).2.2
  have prepare := loopback_echo_prepare_after_client post drained clientRow extra postRows owed deferred
    fourth.hostTurn prepared quietServer quietSpare quietClient
  let start : LoopbackTcpTerminalPreSweep (loopbackTerminalFinishInput pulled) old client spare := {
    closed := drained
    clientRow
    leaving
    clientEntry
    rows
    entries := (congrArg (·.val) table).trans entries
    closedState
    closedReports := rfl
    closedReset
    prepared
    reports
    now := rfl
    touched := rfl
    room := roomAfter.trans room
    pending := pendingAfter.trans pending
    count := (congrArg UScalar.val liveCount).trans count
    leavingState := rfl
    leavingTag := rfl
    oldTagNonzero, generationFits, oldSlot, oldTag, clientNamed, clientSlot, clientTag, spareKept }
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
  exact ⟨start, bare_ip_loopback_tcp_fifth_close_poll_and_reuse prePull arrive pull due input prepare
    fourth.quiet now changed config fourth.hostMicros start⟩

#print axioms bare_ip_loopback_tcp_released_final_pull_poll_and_reuse

end StackGlue.Poll
