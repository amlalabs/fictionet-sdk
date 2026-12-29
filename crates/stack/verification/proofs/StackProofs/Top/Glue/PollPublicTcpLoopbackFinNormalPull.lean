import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinNormalReport
import TcpLayer.Effect.Tcp.TakesPull
import TcpLayer.Effect.Tcp.PullReportAt
import StackProofs.Lemmas.StandardMessages

/-! # Public pull-phase retention of the actual native close report -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β}
    {target : Result β} (step : run = ok a) (next : f a = target) :
    (do let x ← run; f x) = target := by
  rw [step, Std.bind_ok, next]


local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages
private abbrev udpSockMem := vecUdpSocketsMemory .Off
local notation "pullTcp" => Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull

private theorem u64_max_eq : core.num.U64.MAX = 18446744073709551615#u64 :=
  UScalar.eq_of_val_eq rfl

private theorem keep_normal_report (ss : AppVecSockets) (host : AppVecTcpHost)
    (entry : sockets.TcpEntry) (generation : U64)
    (entryAt : ss.tcp.entries.val[0]? = some entry) :
    sockets.tcp.TcpSockets.keep_report vecTcpSocketsMemory { ss.tcp with host := host }
      { row := 0#usize, generation := generation } .ClosedNormally =
      ok { ss.tcp with host := host } := by
  unfold sockets.tcp.TcpSockets.keep_report
  have write : vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut ss.tcp.entries =
      ok (ss.tcp.entries.slice, fun s => alloc.vec.Vec.mk s) := rfl
  have read : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
      ss.tcp.entries.slice 0#usize =
      ok (some entry, fun x => ss.tcp.entries.slice.set_opt 0#usize x) := by
    change ok (ss.tcp.entries.val[0]?, _) = _
    rw [entryAt]
  have restore : alloc.vec.Vec.mk (ss.tcp.entries.slice.set_opt 0#usize (some entry)) =
      ss.tcp.entries := by
    apply alloc.vec.Vec.ext
    change (ss.tcp.entries.slice.set_opt 0#usize (some entry)).val = ss.tcp.entries.val
    rw [Slice.set_opt_val_eq, list_set_opt_some]
    obtain ⟨inside, found⟩ := List.getElem?_eq_some_iff.mp entryAt
    subst entry
    exact List.set_getElem_self inside
  simp only [write, Std.bind_ok, Std.uncurry_apply_pair, read]
  cases entry.opened with
  | none => simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, restore]
  | some opened => by_cases same : opened = generation <;>
      simp only [same, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, restore]

/-- At time zero a pull of a host that owes a report is its report's. -/
theorem loopback_pull_owed {host : AppVecTcpHost} (owed : host.reports_owed = true) (clock : host.clock = 0#u64) :
    pullTcp vecTcpMemory host 0#u64 = Tcp.pull_report vecTcpMemory host := by
  have atZero : TcpLayerStepClock.clockAt 0#u64 = 0#u64 := TcpLayerStepClock.clockAt_of_lt _ (by scalar_tac)
  rw [TcpLayerTopClosePull.takes_pull_spec, ite_eq_left owed,
    ite_eq_right (by rw [clock, atZero]; exact Nat.lt_irrefl _)]

/-- Pulling the sole close report leaves the physical entry available for the
subsequent native sweep and returns the exact report-free TCP host. -/
theorem loopback_native_socket_drain_server_normal_report
    (ss : AppVecSockets) (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (entry : sockets.TcpEntry) (entryAt : ss.tcp.entries.val[0]? = some entry)
    (rows : ss.tcp.host.rows = loopbackTcpRowsOf server client extra)
    (clock : ss.tcp.host.clock = 0#u64) (owed : ss.tcp.host.reports_owed = true)
    (report : LoopbackSoleNormalReport server)
    (quietClient : client.reports.pending = false)
    (quietExtra : ∀ row, extra = some row → row.reports.pending = false) :
    sockets.tcp.TcpSockets.pull_reports vecTcpSocketsMemory ss.tcp 0#u64 =
      ok (true, { ss.tcp with host :=
        { loopbackNormalReportHost ss.tcp.host server client extra with reports_owed := false } }) := by
  let one := loopbackNormalReportHost ss.tcp.host server client extra
  let two : AppVecTcpHost := { one with reports_owed := false }
  obtain ⟨first, second⟩ :=
    loopback_native_drain_server_normal_report ss.tcp.host server client extra rows report
      quietClient quietExtra
  have firstTcp : pullTcp vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host 0#u64 =
      ok (.Up (.Report
        { «name» := { row := 0#usize, generation := server.generation }, report := .ClosedNormally }),
        one) :=
    (loopback_pull_owed owed clock).trans first
  have secondTcp : pullTcp vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst one 0#u64 = ok (.Nothing, two) :=
    (loopback_pull_owed (host := one) owed clock).trans second
  have pass1 : sockets.tcp.TcpSockets.pull_one vecTcpSocketsMemory ss.tcp 0#u64 =
      ok (true, { ss.tcp with host := one }) := by
    unfold sockets.tcp.TcpSockets.pull_one
    rw [firstTcp, Std.bind_ok, Std.uncurry_apply_pair]
    exact thenOk (keep_normal_report ss one entry server.generation entryAt) rfl
  have pass2 : sockets.tcp.TcpSockets.pull_one vecTcpSocketsMemory { ss.tcp with host := one } 0#u64 =
      ok (false, { ss.tcp with host := two }) := by
    unfold sockets.tcp.TcpSockets.pull_one
    rw [secondTcp, Std.bind_ok, Std.uncurry_apply_pair]
  unfold sockets.tcp.TcpSockets.pull_reports sockets.tcp.TcpSockets.keep_reports
  rw [pass1, Std.bind_ok, Std.uncurry_apply_pair, ite_eq_left rfl,
    sockets.tcp.TcpSockets.keep_reports_loop.eq_def,
    pass2, Std.bind_ok, Std.uncurry_apply_pair, ite_eq_right (by decide), Std.bind_ok]

def loopbackNormalReportPulledSockets (ss : AppVecSockets) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) : AppVecSockets :=
  let host := { loopbackNormalReportHost ss.tcp.host server client extra with reports_owed := false }
  { ss with tcp := { ss.tcp with host := host, touched := true, reported := true }, udp_quiet := true }

/-- On the actual bare-IP interface the pull phase records the TCP report,
leaves the entry in place, and returns without a lower-layer event. -/
theorem bare_ip_loopback_pull_phase_server_normal_report
    (ifc : ifaceOn! lm R0 MB0) (ss : AppVecSockets)
    (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (entry : sockets.TcpEntry) (entryAt : ss.tcp.entries.val[0]? = some entry)
    (quiet : BareIpLoopbackStackQuiet ifc.stack)
    (rows : ss.tcp.host.rows = loopbackTcpRowsOf server client extra)
    (clock : ss.tcp.host.clock = 0#u64) (owed : ss.tcp.host.reports_owed = true)
    (report : LoopbackSoleNormalReport server)
    (quietClient : client.reports.pending = false)
    (quietExtra : ∀ row, extra = some row → row.reports.pending = false)
    (udpErr : ss.udp.udp.send_error = none) (udpCount : ss.udp.count = 0#usize) :
    iface.InterfaceOf.pull_phase lm.mem vecTcpSocketsMemory udpSockMem ifc ss =
      ok (true, ifc, loopbackNormalReportPulledSockets ss server client extra) := by
  have tcpPull := loopback_native_socket_drain_server_normal_report ss server client extra entry
    entryAt rows clock owed report quietClient quietExtra
  let out := loopbackNormalReportPulledSockets ss server client extra
  have stackPull : Stack.pull lm.mem (sockets.SocketSet.Insts.Fictionet_stackUpper vecTcpSocketsMemory udpSockMem)
      ifc.stack ss = ok (false, ifc.stack, out) := by
    unfold Stack.pull
    rw [quiet.linkOwedUpLen, quiet.lastNow, quiet.linkDue, u64_max_eq]
    have noLink : (decide ((0#usize : Usize) > 0#usize) ||
        decide ((0#u64 : U64) ≥ 18446744073709551615#u64)) = false := by decide
    rw [noLink]
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair]
    have waits : sockets.udp.UdpSockets.waiting udpSockMem ss.udp = ok false := by
      simp [sockets.udp.UdpSockets.waiting, udpCount]
    rw [quiet.lastNow, show sockets.SocketSet.Insts.Fictionet_stackUpper.pull vecTcpSocketsMemory udpSockMem ss 0#u64 =
        ok out from StackEffect.socketSet_pull_transports_iff.mpr
          ⟨_, StackEffect.socketSet_pull_tcp_iff.mpr ⟨_, _, tcpPull, rfl⟩,
            .inl ⟨udpErr, waits, by simp [out, loopbackNormalReportPulledSockets]⟩⟩, Std.bind_ok]
  unfold iface.InterfaceOf.pull_phase Stack.poll_maintenance_now
  rw [stackPull, Std.bind_ok]
  have sync : Stack.sync6 lm.mem ifc.stack = ok (false, ifc.stack) := by
    unfold Stack.sync6 fictionet_layer_ip.Host.configured6
    rw [Std.bind_ok, quiet.ipSixSync, ite_eq_left rfl]
  exact thenOk (a := (false, ifc.stack, out)) (thenOk sync rfl) rfl

/-- Chain the exact received final ACK to the native public pull and expose the
pre-sweep sockets with the original leaving entry still present. -/
theorem bare_ip_loopback_tcp_last_ack_pull
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {server receiver : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (fourth : LoopbackTcpFourthClosePoll ifc ss packet server receiver extra)
    (closed : LoopbackTcpRow) (flows : _)
    (entry : sockets.TcpEntry) (entryAt : fourth.socketsAfter.tcp.entries.val[0]? = some entry)
    (clock : fourth.socketsAfter.tcp.host.clock = 0#u64)
    (report : LoopbackSoleNormalReport closed)
    (quietClient : (loopbackPureAckSentRow receiver).reports.pending = false)
    (quietExtra : ∀ row, extra = some row → row.reports.pending = false)
    (udpErr : fourth.socketsAfter.udp.udp.send_error = none)
    (udpCount : fourth.socketsAfter.udp.count = 0#usize)
    (receive : let host : AppVecTcpHost := { fourth.socketsAfter.tcp.host with
        rows := loopbackTcpRowsOf closed (loopbackPureAckSentRow receiver) extra
        reports_owed := true
        flows }
      iface.ingress.InterfaceOf.receive_frames true false lm.mem bareIpLoopbackDevice vecTcpSocketsMemory
        udpSockMem fourth.ifcAfter loopbackZeroInstant ⟨[fourth.frame], none⟩ (tableClocked fourth.socketsAfter 0#u64) =
        ok (true, fourth.ifcAfter, ⟨[], none⟩, loopbackPeerFinReceivedSockets fourth.socketsAfter host)) :
    let client := loopbackPureAckSentRow receiver
    let host : AppVecTcpHost := { fourth.socketsAfter.tcp.host with
      rows := loopbackTcpRowsOf closed client extra
      reports_owed := true
      flows }
    let received := loopbackPeerFinReceivedSockets fourth.socketsAfter host
    let pulled := loopbackNormalReportPulledSockets received closed client extra
    iface.ingress.InterfaceOf.receive_frames true false lm.mem bareIpLoopbackDevice vecTcpSocketsMemory
      udpSockMem fourth.ifcAfter loopbackZeroInstant ⟨[fourth.frame], none⟩ (tableClocked fourth.socketsAfter 0#u64) =
        ok (true, fourth.ifcAfter, ⟨[], none⟩, received) ∧
    iface.InterfaceOf.pull_phase lm.mem vecTcpSocketsMemory udpSockMem fourth.ifcAfter received =
        ok (true, fourth.ifcAfter, pulled) ∧
    pulled.tcp.host.rows = loopbackTcpRowsOf (loopbackNormalReportDrainedRow closed) client extra ∧
    pulled.tcp.host.reports_owed = false ∧ pulled.tcp.reported = true ∧ pulled.tcp.touched = true ∧
    pulled.tcp.input = true ∧ pulled.tcp.due_at = 0#u64 ∧
    pulled.tcp.entries = fourth.socketsAfter.tcp.entries ∧
    pulled.tcp.count = fourth.socketsAfter.tcp.count ∧
    pulled.tcp.pending = fourth.socketsAfter.tcp.pending ∧
    pulled.tcp.room_given = fourth.socketsAfter.tcp.room_given ∧
    pulled.arrived_changed = true ∧ pulled.udp_quiet = true := by
  dsimp only
  refine ⟨receive, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact bare_ip_loopback_pull_phase_server_normal_report fourth.ifcAfter _
    closed (loopbackPureAckSentRow receiver) extra entry entryAt fourth.quiet
    rfl clock rfl report quietClient quietExtra udpErr udpCount

#print axioms loopback_native_socket_drain_server_normal_report
#print axioms bare_ip_loopback_pull_phase_server_normal_report
#print axioms bare_ip_loopback_tcp_last_ack_pull

end StackGlue.Poll
