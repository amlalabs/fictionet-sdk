import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleEcho
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleSwept
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReleasedComplete
import StackProofs.Top.Glue.PollPublicTcpLifecycleServer
import StackProofs.Top.Glue.ClockedSocketsSelf
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpPollWhole

/-! # The end with the accepted socket released

Both sides close and the server's handle is given up before the last ACK. Its row keeps its entry
until a poll takes that ACK: TCP hands over one report, that the connection closed normally, and
the sweep frees the entry. The same for a table of two rows and of three. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- No entry is free, so the add is refused and changes nothing. -/
private theorem no_free_row {ss : AppVecSockets} {server client : LoopbackTcpRow} {first second : sockets.TcpEntry}
    {spare : Option (LoopbackTcpRow × sockets.TcpEntry)}
    (rows : ss.tcp.host.rows = loopbackTcpRowsOf server client (spare.map Prod.fst))
    (entries : ss.tcp.entries.val = loopbackEntriesList first second (spare.map Prod.snd))
    (firstBusy : first.state ≠ .Free) (secondBusy : second.state ≠ .Free)
    (thirdBusy : ∀ third, spare.map Prod.snd = some third → third.state ≠ .Free) :
    sockets.SocketSet.add_tcp Net.tcp Net.udp ss = ok (.Err (), ss) := by
  have count : sockets.tcp.TcpSockets.rows Net.tcp ss.tcp = ok (loopbackEntriesCount (spare.map Prod.snd)) := by
    unfold sockets.tcp.TcpSockets.rows Tcp.memory
    rw [Std.bind_ok]
    change tcpRows.count ss.tcp.host.rows = _
    rw [rows, loopbackTcpRowsOf_count]
    cases spare <;> rfl
  refine tcp_add_full_table_rejected Net.storage.tcpEntries (es := ss.tcp.entries.slice) rfl count ?_ ?_
  · intro i inside
    change ∃ e, ss.tcp.entries.val[i.val]? = some e ∧ _
    rw [entries]
    generalize i.val = at_ at inside
    cases spare with
    | none =>
      have : at_ < 2 := inside
      match at_, this with
      | 0, _ => exact ⟨_, rfl, firstBusy⟩
      | 1, _ => exact ⟨_, rfl, secondBusy⟩
    | some spare =>
      have : at_ < 3 := inside
      match at_, this with
      | 0, _ => exact ⟨_, rfl, firstBusy⟩
      | 1, _ => exact ⟨_, rfl, secondBusy⟩
      | 2, _ => exact ⟨_, rfl, thirdBusy _ rfl⟩
  · intro s back view
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj view)
    rfl

variable {ifc : iface.InterfaceOf 7172#usize 6000#usize} {ss : AppVecSockets} {packet : Slice U8}
  {sent : LoopbackTcpRow} {spare : Option (LoopbackTcpRow × sockets.TcpEntry)}
  {client : sockets.TcpHandle} {out : Slice U8} {serverEnd : U64}
  {echo : LoopbackTcpEchoFourthFifth ifc ss packet sent (spare.map Prod.fst) client out serverEnd}
  {two : LoopbackTcpEchoFirstTwoClose echo} {server : sockets.TcpHandle}
  {released : LoopbackTcpEchoAcceptedRelease two server}

/-- What the native pull hands over on the state the last receive left: one report, then nothing. -/
private theorem one_report (run : LoopbackTcpReleasedCloseRun (spare := spare) released)
    (quiet : ∀ row, spare.map Prod.fst = some row → row.reports.pending = false) :
    let host := loopbackLastAckReceivedHost run.fourth.socketsAfter.tcp.host run.lastAck.closed run.receiver
      (spare.map Prod.fst) run.lastAck.flows
    ∃ once twice, handsOver host =
        ok (.Up (.Report ⟨⟨0#usize, run.lastAck.closed.generation⟩, .ClosedNormally⟩), once) ∧
      handsOver once = ok (.Nothing, twice) := by
  intro host
  have clock : host.clock = 0#u64 := run.fourth.hostClock
  obtain ⟨first, second⟩ := loopback_native_drain_server_normal_report host run.lastAck.closed
    (loopbackPureAckSentRow run.receiver) (spare.map Prod.fst) rfl run.lastAck.report run.lastAck.clientQuiet.1 quiet
  have pulls (at_ : AppVecTcpHost) (owed : at_.reports_owed = true) (clock : at_.clock = 0#u64) :
      handsOver at_ = Tcp.pull_report vecTcpMemory at_ := by
    change Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
      vecTcpMemory at_ 0#u64 = _
    rw [TcpEffect.Tcp.takes_pull_eq, ite_eq_left owed, TcpEffect.Tcp.pull_report_at_eq,
      loopback_step_clock_zero _ clock, Std.bind_ok, Std.uncurry_apply_pair]
  exact ⟨_, _, (pulls host rfl clock).trans first, (pulls (loopbackNormalReportHost host run.lastAck.closed
    (loopbackPureAckSentRow run.receiver) (spare.map Prod.fst)) rfl clock).trans second⟩

/-- The state the last receive starts at has its TCP clock at the stack's zero already. -/
private theorem fourth_poll_table_clock (run : LoopbackTcpReleasedCloseRun (spare := spare) released) :
    run.fourth.socketsAfter.tcp.now = 0#u64 := by
  have low : run.third.ifcAfter.stack.last_now ≤ facade.MAX_INSTANT_MS := by
    rw [run.third.quiet.lastNow]; exact Nat.zero_le _
  have read : fictionet_core.clock.micros_to_ms run.third.ifcAfter.now.micros =
      ok run.third.ifcAfter.stack.last_now := by
    rw [run.third.now, run.third.quiet.lastNow]
    obtain ⟨ms, ran, value, _⟩ := micros_to_ms_spec loopbackZeroInstant.micros
    rw [ran]
    exact congrArg ok (UScalar.eq_of_val_eq (value.trans rfl))
  have set := public_poll_sets_tcp_clock (driver := bareIpLoopbackDevice) (tcp := vecTcpSocketsMemory)
    (udp := vecUdpSocketsMemory .Off) (start := ⟨run.third.ifcAfter, ⟨[run.third.frame], none⟩, run.third.socketsAfter⟩)
    (out := ⟨run.fourth.ifcAfter, ⟨[run.fourth.frame], none⟩, run.fourth.socketsAfter⟩)
    vecTcpStorageLaws.rows vecTcpEntriesLawful low read run.fourth.poll
  exact set.trans run.fourth.quiet.lastNow

theorem released_end (run : LoopbackTcpReleasedCloseRun (spare := spare) released)
    (plan : LoopbackTcpReleasedFixturePlan released (spare.map Prod.snd))
    (mintedServer : server.tag ≠ 0#u64) (mintedClient : client.tag ≠ 0#u64) (port : U16)
    (listener : Option sockets.TcpHandle)
    (quiet : ∀ row, spare.map Prod.fst = some row → row.reports.pending = false)
    (busy : ∀ entry, spare.map Prod.snd = some entry → entry.state ≠ .Free)
    (listens : ∀ handle, listener = some handle → handle.row = 2#u32 ∧
      ∃ row, spare = some (row, loopbackRearmedListenerEntry handle.tag port) ∧ row.incarnation.state = .Listen ∧
        RingWf (bufLaw vecTcpStorageLaws) row.send_buffer) :
    ∃ e : ReleasedEnd server client hello out echo.fourth.ifcAfter echo.fifth.socketsAfter,
      e.Facts ∧ StillListens listener e.reuse.reused := by
  obtain ⟨start, ⟨fifth⟩⟩ := run.terminal
  have sameRow : start.clientRow = loopbackPureAckSentRow run.receiver := by
    have here := loopbackTcpRowsOf_row1 start.closed start.clientRow (spare.map Prod.fst)
    rw [← start.rows] at here
    exact Option.some.inj (Library.ok_inj (here.symm.trans (loopbackTcpRowsOf_row1 _ _ _)))
  obtain ⟨reuse, again, same_, listens_⟩ := reuse_of_swept fifth.reuse hello out mintedClient
    (by rw [sameRow]; exact run.reverse.state)
    (by rw [sameRow]; change RingWf _ run.receiver.send_buffer; rw [run.reverse.sendRing]; exact run.firstAck.readback.sendRing)
    port listener listens
  have stale := refused_of_names mintedServer released.release.stale.rowOfErr hello out
  have slot : server.row.val = 0 := by rw [plan.serverSlot]; rfl
  have leaving : run.fourth.socketsAfter.tcp.entries.val[0]? = some start.leaving := by
    refine (congrArg (fun entries : List sockets.TcpEntry => entries[0]?) start.entries).trans ?_
    cases spare <;> rfl
  have swept : fifth.reuse.swept.tcp.entries.val[0]? = some { start.leaving with state := .Free } := by
    rw [fifth.reuse.sweptEntries]
    cases spare <;> rfl
  have received := run.lastAck.receive
  rw [clockedSockets_self _ (fourth_poll_table_clock run)] at received
  let e : ReleasedEnd server client hello out echo.fourth.ifcAfter echo.fifth.socketsAfter := {
    mintedServer, mintedClient
    iface1 := two.first.ifcAfter, iface2 := two.second.ifcAfter, iface3 := run.third.ifcAfter
    iface4 := run.fourth.ifcAfter, iface5 := run.fourth.ifcAfter
    s₁ := two.first.socketsAfter, s₂ := two.second.socketsAfter, s₃ := run.third.socketsAfter
    s₄ := run.fourth.socketsAfter, s₅ := fifth.reuse.swept, released := released.release.released
    clientClosed := two.first.closed.tcp
    serverClosed := (loopbackServerCloseSockets two.second.socketsAfter (loopbackPureAckSentRow two.receiver)
      two.first.sent (spare.map Prod.fst) released.entry).tcp
    fin := two.first.frame, finAck := two.second.frame, lastFin := run.third.frame, lastAck := run.fourth.frame
    waiting := released.status
    closeClient := two.first.close
    poll₁ := Polled.from two.first.closedSockets two.first.poll
    poll₂ := two.second.poll
    status := released.statusCall
    closeServer := released.release.close
    release := released.release.release
    early := stale
    full := no_free_row (by rw [released.release.host]) plan.plan.entries (by simp [loopbackServerLeavingEntry])
      (by rw [plan.plan.clientNamed]; simp) busy
    poll₃ := run.third.poll
    poll₄ := run.fourth.poll
    poll₅ := fifth.poll
    reuse }
  obtain ⟨once, twice, up, nothing⟩ := one_report run quiet
  refine ⟨e, ⟨⟨released.state, released.mayRecv, released.recvQueue, released.sendQueue⟩, ⟨?_, ?_⟩, again⟩,
    by rw [show e.reuse.reused = fifth.reuse.reused from same_]; exact listens_⟩
  · refine ⟨_, _, run.lastAck.closed, _, once, twice, received, ?_, run.lastAck.state, up, slot.symm, rfl, nothing⟩
    rw [slot]
    cases spare <;> rfl
  · exact ⟨start.leaving, { start.leaving with state := .Free }, by rw [slot]; exact leaving, start.leavingState, by rw [slot]; exact swept, rfl, rfl⟩

#print axioms released_end

end StackGlue.Poll.TcpLoopback
