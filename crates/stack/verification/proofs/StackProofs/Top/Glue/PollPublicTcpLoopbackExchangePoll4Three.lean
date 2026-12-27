import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckTakeThree

/-! # Fourth native bare-IP TCP poll with three allocated arena rows -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpSockMem := vecUdpSocketsMemory .Off

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
variable {id : U32} {tcpKey udpKey : Array U8 32#usize}
variable {f : BareIpLoopbackTcpThreeFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
variable {serverPort clientPort : U16}
variable {opened : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort}
variable {p1 : BareIpLoopbackThreePoll1Outcome opened}
variable {p2 : BareIpLoopbackThreePoll2Outcome p1}

/-- The native SYN, SYN-ACK and pure ACK output keep the initial absent
sent-cookie record on the host returned by the third public poll. -/
theorem bare_ip_loopback_three_tcp_poll3_cookie_sent_at_none
    (p3 : BareIpLoopbackThreePoll3Outcome p2) :
    p3.ss3.tcp.host.cookie_sent_at = none := by
  rw [p3.ss3TcpHost, p3.ackTx.hostAfterEq]
  change p2.synAckTx.hostAfter.cookie_sent_at = none
  rw [p2.synAckTx.hostAfterEq]
  change p1.ss1.tcp.host.cookie_sent_at = none
  rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
  exact opened.hostCookieSentAt

/-- The first three polls keep the host's microseconds at zero. -/
theorem bare_ip_loopback_three_tcp_poll3_micros (p3 : BareIpLoopbackThreePoll3Outcome p2) :
    p3.ss3.tcp.host.micros = 0#u64 := by
  rw [p3.ss3TcpHost, p3.ackTx.hostAfterEq]
  change p2.synAckTx.hostAfter.micros = 0#u64
  rw [p2.synAckTx.hostAfterEq]
  change p1.ss1.tcp.host.micros = 0#u64
  rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
  exact opened.hostMicros

/-- Both established rows and the original closed spare are quiet at time zero.
The native scan begins at turn 2 and visits all three rows. -/
theorem bare_ip_loopback_three_tcp_prepare_quiet
    (p3 : BareIpLoopbackThreePoll3Outcome p2) (server : LoopbackTcpRow) (host : AppVecTcpHost)
    (rows : host.rows = loopbackThreeTcpRows server p3.ackTx.clientQuiet f.closedRow)
    (clock : host.clock = 0#u64) (owed : host.owed_len = 0#usize)
    (deferred : host.deferred_mask = 0#u8) (turn : host.turn = 2#usize)
    (prepared : host.prepared = .Nothing) (serverQuiet : LoopbackFinalAckServerQuiet server)
    (spareWake : f.closedRow.incarnation.timers.wake = seq.FAR) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      vecTcpMemory host 0#u64 = ok (none, host) := by
  have serverCall : Tcp.offer vecTcpMemory host 0#usize 0#u64 = ok (none, host) :=
    loopback_tcp_row_prepare_quiet_at host server 0#usize (by rw [rows]; rfl) (by rw [rows]; rfl)
      clock serverQuiet.wake serverQuiet.owes
  have clientCall : Tcp.offer vecTcpMemory host 1#usize 0#u64 = ok (none, host) :=
    loopback_tcp_row_prepare_quiet_at host p3.ackTx.clientQuiet 1#usize (by rw [rows]; rfl)
      (by rw [rows]; rfl) clock
      (by simp [p3.ackTx.clientFields.timers]; unfold conn.Timers.NONE seq.FAR; decide)
      p3.ackTx.clientFields.owes
  have choose := loopback_three_choose_quiet_from_spare host server p3.ackTx.clientQuiet f.closedRow
    rows owed deferred turn f.closedState f.closedOwes spareWake serverCall clientCall
  have unchanged : { host with prepared := .Nothing } = host := by
    rw [← prepared]
  rw [TcpEffect.Tcp.layer_prepare_eq, choose, Std.bind_ok, Std.uncurry_apply_pair, unchanged]

/-- The real fourth poll finishes on the host that consumed the final ACK. -/
structure BareIpLoopbackThreePoll4Outcome
    (p3 : BareIpLoopbackThreePoll3Outcome p2) (ackedHost : AppVecTcpHost) where
  ss4 : AppVecSockets
  poll4 :
    iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem p3.iface3
      loopbackZeroInstant ⟨[p3.ackFrame], none⟩ p3.ss3 =
      ok (.SocketStateChanged, p3.iface3, ⟨[], none⟩, ss4)
  tcpHost : ss4.tcp.host = ackedHost
  tcpSet : ss4.tcp.set = p3.ss3.tcp.set
  tcpEntries : ss4.tcp.entries = p3.ss3.tcp.entries
  udp : ss4.udp = p3.ss3.udp
  configGen : ss4.config_gen = p3.ss3.config_gen
  tcpNow : ss4.tcp.now = 0#u64
  tcpDueAt : ss4.tcp.due_at = 0#u64
  tcpCount : ss4.tcp.count = p3.ss3.tcp.count
  tcpPending : ss4.tcp.pending = false
  tcpRoomGiven : ss4.tcp.room_given = false

/-- Compose the fourth public poll from the exact native ACK receive and the
quiet native successor. The facade executes its actual pull, egress and sweep. -/
theorem bare_ip_loopback_three_tcp_poll4_after_ack
    (p3 : BareIpLoopbackThreePoll3Outcome p2) (bytes : Slice U8) (ackedHost : AppVecTcpHost)
    (payload : bytes.val = p3.ackFrame.val.drop 20)
    (nativeTake : Tcp.take_with_mtu vecTcpMemory p3.ss3.tcp.host
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) bytes
      .Taken false 0#u64 p3.ss3.tcp.host.device_mtu = ok (.Row 0#usize, ackedHost))
    (noReports : ackedHost.reports_owed = false)
    (quietPrepare : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      vecTcpMemory ackedHost 0#u64 = ok (none, ackedHost)) :
    Nonempty (BareIpLoopbackThreePoll4Outcome p3 ackedHost) := by
  have takeEverySlice (segment : Slice U8) (same : segment.val = p3.ackFrame.val.drop 20) :
      Tcp.take_with_mtu vecTcpMemory p3.ss3.tcp.host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) segment
        .Taken false 0#u64 p3.ss3.tcp.host.device_mtu = ok (.Row 0#usize, ackedHost) := by
    have segmentEq : segment = bytes := Slice.ext segment bytes (same.trans payload.symm)
    rw [segmentEq]
    exact nativeTake
  have received := bare_ip_loopback_receive_one_tcp_frame p3.iface3 { tableClocked p3.ss3 0#u64 with udp_quiet := true } p3.ackFrame p3.ipDatagram
    (.Row 0#usize) ackedHost p3.quiet3
    (by rw [p3.ss3TcpCount]; decide)
    (by rw [p3.frameLen]; decide) (by rw [p3.frameLen]; decide)
    p3.ipv4Encodes p3.ipIhl (by rw [p3.ipTotalLen, p3.frameLen])
    p3.ipTos p3.ipMf p3.ipFragOff p3.ipProto p3.ipSrc p3.ipDst takeEverySlice
  let receivedSockets : AppVecSockets :=
    { p3.ss3 with
      tcp := { p3.ss3.tcp with host := ackedHost, now := 0#u64, due_at := 0#u64, input := true, touched := true },
      arrived_changed := true }
  have prePulled := bare_ip_loopback_pull_phase_quiet p3.iface3 (tableClocked p3.ss3 0#u64) p3.quiet3
    (by
      rw [p3.ss3TcpHost, p3.ackTx.hostAfterEq]
      change p2.synAckTx.hostAfter.reports_owed = false
      rw [p2.synAckTx.hostAfterEq]
      change p1.ss1.tcp.host.reports_owed = false
      rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
      exact opened.hostReportsOwed)
    p3.ss3UdpSendErr p3.ss3UdpCount
  have pulled := bare_ip_loopback_pull_phase_quiet p3.iface3 { receivedSockets with udp_quiet := true } p3.quiet3
    noReports p3.ss3UdpSendErr p3.ss3UdpCount
  let pulledSockets : AppVecSockets := { receivedSockets with udp_quiet := true }
  let waitingSweep : AppVecSockets :=
    { pulledSockets with tcp := { pulledSockets.tcp with now := 0#u64, input := false, touched := true } }
  let finalSockets : AppVecSockets :=
    { waitingSweep with
      tcp := { waitingSweep.tcp with touched := false, called := false, reported := false }
      arrived_changed := false }
  have swept : sockets.upper.SocketSet.finish_egress_poll vecTcpSocketsMemory udpSockMem waitingSweep =
      ok (waitingSweep.arrived_changed || (waitingSweep.tcp.called || waitingSweep.tcp.reported), finalSockets) := by
    unfold sockets.upper.SocketSet.finish_egress_poll
    have touched : waitingSweep.tcp.touched = true := rfl
    have noRoom : waitingSweep.tcp.room_given = false := p3.ss3TcpRoomGiven
    have noPending : waitingSweep.tcp.pending = false := p3.ss3TcpPending
    rw [touched, ite_eq_left rfl]
    simp [noRoom, noPending, finalSockets]
  have finished := bare_ip_loopback_egress_quiet_multi p3.iface3 pulledSockets finalSockets
    (waitingSweep.arrived_changed || (waitingSweep.tcp.called || waitingSweep.tcp.reported)) p3.quiet3 rfl rfl
    noReports quietPrepare swept
  have poll : iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem p3.iface3
      loopbackZeroInstant ⟨[p3.ackFrame], none⟩ p3.ss3 =
      ok (.SocketStateChanged, p3.iface3, ⟨[], none⟩, finalSockets) :=
    bare_ip_loopback_poll_synced p3.iface3 p3.iface3 p3.iface3 p3.iface3
      ⟨[p3.ackFrame], none⟩ ⟨[], none⟩ ⟨[], none⟩ p3.ss3 { tableClocked p3.ss3 0#u64 with udp_quiet := true }
      { receivedSockets with udp_quiet := true } pulledSockets finalSockets
      true true .SocketStateChanged p3.quiet3 p3.iface3Now p3.iface3Changed p3.ss3ConfigGen
      (bare_ip_loopback_three_tcp_poll3_micros p3) prePulled received pulled finished
  exact ⟨finalSockets, poll, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, p3.ss3TcpPending, p3.ss3TcpRoomGiven⟩

/-- The two actual established rows and final public poll are tied to
the exact predecessor which emitted the final ACK. -/
structure BareIpLoopbackThreeTcpEstablishedOutcome (p3 : BareIpLoopbackThreePoll3Outcome p2) where
  host : AppVecTcpHost
  server : LoopbackTcpRow
  polled : BareIpLoopbackThreePoll4Outcome p3 host
  rows : polled.ss4.tcp.host.rows = loopbackThreeTcpRows server p3.ackTx.clientQuiet f.closedRow
  serverState : server.incarnation.state = .Established
  serverSendUna : server.incarnation.send.una = p2.synAckTx.srvNext64
  serverSendMax : server.incarnation.send.max = p2.synAckTx.srvNext64
  serverRecvNext : server.incarnation.recv.next = p2.cliNext64
  serverQuiet : LoopbackFinalAckServerQuiet server
  hostClock : host.clock = 0#u64
  hostNativeTurn : host.turn = 2#usize
  hostMtu : host.device_mtu = 1500#u32
  hostGeneration : host.generation = 2#u64
  hostOwedLen : host.owed_len = 0#usize
  hostDeferredMask : host.deferred_mask = 0#u8
  hostPrepared : host.prepared = .Nothing
  hostReportsOwed : host.reports_owed = false
  hostCookieSentAt : host.cookie_sent_at = none
  hostMicros : host.micros = 0#u64

/-- The fourth public poll executes the actual emitted final ACK on the
reached host, completes native egress, and returns both established rows. -/
theorem bare_ip_loopback_three_tcp_poll4_with_timers
    (p3 : BareIpLoopbackThreePoll3Outcome p2)
    (portsDistinct : serverPort ≠ clientPort)
    (closedWake : f.closedRow.incarnation.timers.wake = seq.FAR)
    (fields : BareIpLoopbackServerSynAckFields p2.serverSynRcvd p2.synAckTx.serverAfter
      p2.synAckTx.srvNext64)
    (storage : BareIpLoopbackServerAckStorage p2.synAckTx.serverAfter)
    (early : p2.synAckTx.serverAfter.early.len = 0#usize)
    (keepAlive : p2.synAckTx.serverAfter.incarnation.last_keep_alive = seq.FAR) :
    ∃ result : BareIpLoopbackThreeTcpEstablishedOutcome p3, LoopbackFinalAckServerTimers result.server serverPort clientPort := by
  have fits : (p3.ackFrame.val.drop 20).length ≤ Usize.max :=
    by rw [List.length_drop]; exact Nat.le_trans (Nat.sub_le _ _) p3.ackFrame.length_ineq
  let bytes : Slice U8 := Slice.from (p3.ackFrame.val.drop 20) fits
  have payload : bytes.val = p3.ackFrame.val.drop 20 := Slice.from_val _ _
  obtain ⟨host, server, take, shape, state, una, max, recv, _, quiet, timers⟩ :=
    bare_ip_loopback_three_tcp_take_final_ack_with_timers p2 p3 portsDistinct fields storage early keepAlive bytes payload
  have rows : host.rows = loopbackThreeTcpRows server p3.ackTx.clientQuiet f.closedRow :=
    congrArg (fun h : AppVecTcpHost => h.rows) shape
  have clock : host.clock = 0#u64 := by
    calc
      host.clock = p3.ss3.tcp.host.clock := by nth_rw 1 [shape]
      _ = 0#u64 := by
        rw [p3.ss3TcpHost, p3.ackTx.hostAfterEq]
        change p2.synAckTx.hostAfter.clock = 0#u64
        rw [p2.synAckTx.hostAfterEq]
        change p1.ss1.tcp.host.clock = 0#u64
        rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
        exact opened.hostClock
  have owed : host.owed_len = 0#usize := by
    calc
      host.owed_len = p3.ss3.tcp.host.owed_len := by nth_rw 1 [shape]
      _ = 0#usize := by
        rw [p3.ss3TcpHost, p3.ackTx.hostAfterEq]
        change p2.synAckTx.hostAfter.owed_len = 0#usize
        rw [p2.synAckTx.hostAfterEq]
        change p1.ss1.tcp.host.owed_len = 0#usize
        rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
        exact opened.hostOwedLen
  have deferred : host.deferred_mask = 0#u8 := by
    calc
      host.deferred_mask = p3.ss3.tcp.host.deferred_mask := by nth_rw 1 [shape]
      _ = 0#u8 := by
        rw [p3.ss3TcpHost, p3.ackTx.hostAfterEq]
        change p2.synAckTx.hostAfter.deferred_mask = 0#u8
        rw [p2.synAckTx.hostAfterEq]
        change p1.ss1.tcp.host.deferred_mask = 0#u8
        rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
        exact opened.hostDeferredMask
  have turn : host.turn = 2#usize := by
    calc
      host.turn = p3.ss3.tcp.host.turn := by nth_rw 1 [shape]
      _ = 2#usize := p3.ss3NativeTurn
  have generation : host.generation = 2#u64 := by
    calc
      host.generation = p3.ss3.tcp.host.generation := by nth_rw 1 [shape]
      _ = 2#u64 := by
        rw [p3.ss3TcpHost, p3.ackTx.hostAfterEq]
        change p2.synAckTx.hostAfter.generation = 2#u64
        rw [p2.synAckTx.hostAfterEq]
        change p1.ss1.tcp.host.generation = 2#u64
        rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
        exact opened.hostGen
  have prepared : host.prepared = .Nothing := by
    calc
      host.prepared = p3.ss3.tcp.host.prepared := by nth_rw 1 [shape]
      _ = .Nothing := by rw [p3.ss3TcpHost, p3.ackTx.hostAfterEq]
  have noReports : host.reports_owed = false := by
    calc
      host.reports_owed = p3.ss3.tcp.host.reports_owed := by nth_rw 1 [shape]
      _ = false := by
        rw [p3.ss3TcpHost, p3.ackTx.hostAfterEq]
        change p2.synAckTx.hostAfter.reports_owed = false
        rw [p2.synAckTx.hostAfterEq]
        change p1.ss1.tcp.host.reports_owed = false
        rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
        exact opened.hostReportsOwed
  have cookie : host.cookie_sent_at = none := by
    calc
      host.cookie_sent_at = p3.ss3.tcp.host.cookie_sent_at := by nth_rw 1 [shape]
      _ = none := bare_ip_loopback_three_tcp_poll3_cookie_sent_at_none p3
  have mtu : host.device_mtu = 1500#u32 := by
    calc
      host.device_mtu = p3.ss3.tcp.host.device_mtu := by nth_rw 1 [shape]
      _ = 1500#u32 := by
        rw [p3.ss3TcpHost, p3.ackTx.hostAfterEq]
        change p2.synAckTx.hostAfter.device_mtu = 1500#u32
        rw [p2.synAckTx.hostAfterEq]
        change p1.ss1.tcp.host.device_mtu = 1500#u32
        rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]
        exact opened.hostDeviceMtu
  have micros : host.micros = 0#u64 :=
    (congrArg (·.micros) shape).trans (bare_ip_loopback_three_tcp_poll3_micros p3)
  have prepare := bare_ip_loopback_three_tcp_prepare_quiet p3 server host rows clock owed deferred turn
    prepared quiet closedWake
  obtain ⟨polled⟩ := bare_ip_loopback_three_tcp_poll4_after_ack p3 bytes host payload take noReports prepare
  exact ⟨⟨host, server, polled, (by rw [polled.tcpHost]; exact rows), state, una, max, recv, quiet, clock, turn, mtu, generation, owed, deferred, prepared, noReports, cookie, micros⟩, timers⟩

theorem bare_ip_loopback_three_tcp_poll4
    (p3 : BareIpLoopbackThreePoll3Outcome p2)
    (portsDistinct : serverPort ≠ clientPort)
    (closedWake : f.closedRow.incarnation.timers.wake = seq.FAR)
    (fields : BareIpLoopbackServerSynAckFields p2.serverSynRcvd p2.synAckTx.serverAfter
      p2.synAckTx.srvNext64)
    (storage : BareIpLoopbackServerAckStorage p2.synAckTx.serverAfter)
    (early : p2.synAckTx.serverAfter.early.len = 0#usize)
    (keepAlive : p2.synAckTx.serverAfter.incarnation.last_keep_alive = seq.FAR) :
    Nonempty (BareIpLoopbackThreeTcpEstablishedOutcome p3) := by
  obtain ⟨result, _⟩ := bare_ip_loopback_three_tcp_poll4_with_timers p3 portsDistinct closedWake fields storage early keepAlive
  exact ⟨result⟩

#print axioms bare_ip_loopback_three_tcp_poll3_cookie_sent_at_none
#print axioms bare_ip_loopback_three_tcp_poll4
#print axioms bare_ip_loopback_three_tcp_poll4_with_timers

end StackGlue.Poll
