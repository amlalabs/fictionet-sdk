import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinEchoReadback
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoOptionsPair
import StackProofs.Top.Glue.PollPublicTcpLoopbackSendOpen
import StackProofs.Lemmas.StandardMessages

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages

/-- Recover the actual entry read by successful native handle lookup. -/
private theorem entry_of_loopback_client_lookup
    (ts : LoopbackEchoTcpSockets) (handle : sockets.TcpHandle)
    (lookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ts handle = ok (.Ok 1#usize)) :
    ∃ entry : sockets.TcpEntry, ts.entries.val[1]? = some entry := by
  unfold sockets.tcp.TcpSockets.row_of at lookup
  simp only [lift, Std.bind_ok] at lookup
  let slot := UScalar.cast .Usize handle.row
  have storage : vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries =
      ok ts.entries.slice := rfl
  rw [storage, Std.bind_ok] at lookup
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
      ts.entries.slice slot = ok ts.entries.val[slot.val]? := rfl
  rw [get, Std.bind_ok] at lookup
  cases read : ts.entries.val[slot.val]? with
  | none => simp [read] at lookup
  | some entry =>
    by_cases tag : entry.tag = handle.tag
    · have same : slot = 1#usize := by
        simpa only [read, tag, ↓reduceIte, Result.ok.injEq, core.result.Result.Ok.injEq] using lookup
      rw [same] at read
      exact ⟨entry, read⟩
    · simp [read, tag] at lookup

/-- Queuing the FIN clears the native initial-window bit. Only the actual
planner's remaining cold flags matter for the native output branch. -/
theorem loopback_echo_client_operative_fin_ready
    (receiver : LoopbackTcpRow) (fields : LoopbackTcpEchoAckFields receiver)
    (drained : receiver.incarnation.send.max = receiver.incarnation.send.next)
    (sendOpen : receiver.incarnation.send.window ≠ 0#u64 ∧ LoopbackSendOpen receiver.incarnation.send)
    (seqBound : receiver.incarnation.send.next.val + 1 ≤ U64.max)
    (pastIss : receiver.incarnation.send.iss < receiver.incarnation.send.next)
    (hot : receiver.incarnation.cold_mask.val &&& 17 = 0) :
    LoopbackFinOperativeReady (loopbackClientCloseRow (loopbackEchoClientDrained receiver)) := by
  have plan : (loopbackClientCloseRow (loopbackEchoClientDrained receiver)).incarnation.cold_mask &&&
      TcpEffect.planNewColdMask = 0#u8 := by
    apply UScalar.eq_of_val_eq
    change ((receiver.incarnation.cold_mask &&& ~~~conn.COLD_IW) &&& TcpEffect.planNewColdMask).val = 0
    rw [UScalar.val_and, UScalar.val_and, Nat.and_assoc]
    have mask : (~~~conn.COLD_IW : U8).val &&& TcpEffect.planNewColdMask.val = 17 := by
      rw [conn.COLD_IW_eq, TcpEffect.planNewColdMask_eq]
      decide
    rwa [mask]
  have wake : 0#u64 < receiver.incarnation.timers.wake := by
    rw [fields.wake]
    change 0 < seq.FAR.val
    rw [seq.FAR_val]
    decide
  exact {
    state := Or.inl rfl, queued := rfl, sendEmpty := fields.empty
    drainedUna := fields.drained.symm, drainedMax := drained, sendOpen, seqBound, pastIss
    resend := fields.resend, noPathRetry := fields.retry, keepAlive := fields.keepAlive
    reset := fields.reset, idle := fields.idle, planWarm := plan, receiveShift := fields.receiveShift
    recvEdge := fields.edge, recvEmpty := rfl, recvCapacity := fields.recvCap, sendMss := fields.sendMss
    stamps := fields.stamps, network := fields.network, checksum := fields.checksum
    now := fields.now, wake, owes := rfl }

/-- Native client close and its first actual FIN poll continue the same socket
set as the fourth echo poll, client read, and fifth echo poll. -/
theorem bare_ip_loopback_tcp_first_close_after_echo
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {pkt : Slice U8}
    {receiver serverSent serverAcked : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (fourth : LoopbackTcpEchoAckPoll ifc ss pkt true receiver serverSent extra)
    (handle : sockets.TcpHandle) (out : Slice U8)
    (app : LoopbackTcpEchoClientApplication fourth.socketsAfter handle serverSent
      (loopbackPureAckSentRow receiver) extra out)
    (hostRx : AppVecTcpHost)
    (hostExact : hostRx = { app.read.tcp.host with
      rows := loopbackTcpRowsOf serverAcked (loopbackEchoClientDrained receiver) extra
      flows := hostRx.flows })
    (last : LoopbackTcpEchoFifthPoll fourth.ifcAfter app.read fourth.frame hostRx
      serverAcked (loopbackEchoClientDrained receiver) extra)
    (lookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp handle = ok (.Ok 1#usize))
    (fields : LoopbackTcpEchoAckFields receiver)
    (owned : receiver.orphaned = false) (noReports : receiver.reports.pending = false)
    (drained : receiver.incarnation.send.max = receiver.incarnation.send.next)
    (sendOpen : receiver.incarnation.send.window ≠ 0#u64 ∧ LoopbackSendOpen receiver.incarnation.send)
    (seqBound : receiver.incarnation.send.next.val + 1 ≤ U64.max)
    (pastIss : receiver.incarnation.send.iss < receiver.incarnation.send.next)
    (hot : receiver.incarnation.cold_mask.val &&& 17 = 0)
    (retrans : receiver.incarnation.timers.retransmit = seq.FAR)
    (timeWait : 0#u64 < receiver.incarnation.timers.time_wait)
    (idleTimer : 0#u64 < receiver.incarnation.timers.idle) (rto : 0#u64 < rtoMs receiver)
    (serverWake : 0#u64 < serverAcked.incarnation.timers.wake) (serverQuiet : serverAcked.owes = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false)
    (pending : ss.tcp.pending = false)
    (now : ifc.now = loopbackZeroInstant) (unchanged : ifc.changed = false)
    (synced : ss.config_gen = ifc.stack.config_gen)
    (udpErr : ss.udp.udp.send_error = none) (udpCount : ss.udp.count = 0#usize) :
    Nonempty (LoopbackTcpFirstClosePoll fourth.ifcAfter last.socketsAfter handle
      serverAcked (loopbackEchoClientDrained receiver) extra) := by
  have entries := last.readback.tcpEntries.trans (app.entries.trans fourth.readback.tcpEntries)
  have lookupFinal := row_of_of_same_entries entries lookup
  obtain ⟨entry, atEntry⟩ := entry_of_loopback_client_lookup last.socketsAfter.tcp handle lookupFinal
  have first := loopback_echo_client_operative_fin_ready receiver fields drained sendOpen seqBound pastIss hot
  have clock : last.socketsAfter.tcp.host.clock = 0#u64 := by
    rw [last.host]
    calc
      _ = app.read.tcp.host.clock := congrArg (fun h => h.clock) hostExact
      _ = _ := by rw [app.host]; exact fourth.clock
  have fine : last.socketsAfter.tcp.host.micros = 0#u64 := by
    rw [last.host]
    calc
      _ = app.read.tcp.host.micros := congrArg (·.micros) hostExact
      _ = _ := by rw [app.host]; exact fourth.readback.hostMicros
  have turn : last.socketsAfter.tcp.host.turn = loopbackEchoClientTurn extra := by
    rw [last.host]
    calc
      _ = app.read.tcp.host.turn := congrArg (fun h => h.turn) hostExact
      _ = _ := by rw [app.host]; exact fourth.turn
  have owes : last.socketsAfter.tcp.host.owed_len = 0#usize := by
    rw [last.host]
    calc
      _ = app.read.tcp.host.owed_len := congrArg (fun h => h.owed_len) hostExact
      _ = _ := by rw [app.host]; exact fourth.owed
  have deferred : last.socketsAfter.tcp.host.deferred_mask = 0#u8 := by
    rw [last.host]
    calc
      _ = app.read.tcp.host.deferred_mask := congrArg (fun h => h.deferred_mask) hostExact
      _ = _ := by rw [app.host]; exact fourth.deferred
  have reports : last.socketsAfter.tcp.host.reports_owed = false := by
    rw [last.host]
    calc
      _ = app.read.tcp.host.reports_owed := congrArg (fun h => h.reports_owed) hostExact
      _ = _ := by rw [app.host]; exact fourth.reports
  have noPending := last.readback.pending.trans
    (app.pending.trans (fourth.readback.pending.trans pending))
  have readConfig : app.read.config_gen = fourth.socketsAfter.config_gen := by rw [app.otherSockets]
  have cfg := last.readback.socketConfig.trans (readConfig.trans
    (fourth.readback.socketConfig.trans (synced.trans fourth.readback.stackConfig.symm)))
  have udp : last.socketsAfter.udp = ss.udp := by
    rw [last.readback.udp, app.otherSockets]
    exact fourth.readback.udp
  exact bare_ip_loopback_tcp_first_close_poll_operative last handle entry atEntry lookupFinal
    fields.state owned fields.fin noReports first clock fine last.readback.tcpNow turn owes deferred reports
    retrans timeWait idleTimer rto serverWake serverQuiet spareQuiet noPending
    (fourth.readback.now.trans now) (fourth.readback.changed.trans unchanged) cfg
    (by rw [udp]; exact udpErr) (by rw [udp]; exact udpCount)

#print axioms loopback_echo_client_operative_fin_ready
#print axioms bare_ip_loopback_tcp_first_close_after_echo

end StackGlue.Poll
