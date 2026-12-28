import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoSpec
import StackProofs.Lemmas.StandardMessages

/-! # Constructive bare-IP loopback TCP echo poll execution

Proves Statement 1 (`bare_ip_loopback_tcp_echo_from_established`) and its
intermediate `recv_slice` counterpart
(`bare_ip_loopback_tcp_server_recv_slice_counterpart`) over real
`InterfaceOf.poll` calls for both two-row (`handoffFullUnarmed`) and three-row
(`handoffWithRearm`) fixtures. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)
local notation:max "wireBytes" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private abbrev udpSockMem := vecUdpSocketsMemory .Off
private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Statement 1 (Constructive Echo): from any reached post-handshake
`LoopbackTcpEstablishedPairAnchor` (two-row `fullUnarmed` or three-row
`withRearm`), executes client `send_slice`, five echo polls over
`bareIpLoopbackDevice`, server README `peek_slice` + `send_slice` + `consume`
(with past-first-run refusal), and client `recv_slice` returning the exact
6-byte payload `b"hello\n"`, yielding a pristine post-echo anchor. -/
theorem bare_ip_loopback_tcp_echo_from_established
    {serverPort clientPort : U16} {tail : LoopbackListenerReplenishTail serverPort}
    (a : LoopbackTcpEstablishedPairAnchor serverPort clientPort tail)
    (w : LoopbackTcpEchoWireSteps a)
    (scratch clientOut : Slice U8)
    (hScratchFits : 6 ≤ scratch.length) (hOutFits : 6 ≤ clientOut.length) :
    Nonempty (BareIpLoopbackTcpEchoOutcome a scratch clientOut) := by
  -- 1. Client native send_slice of loopbackEchoPayload (6 bytes)
  have hCliSendCap : ((bufLaw vecTcpStorageLaws).view a.clientRow0.send_buffer.storage).length = 8192 := by
    have hAs := (bufLaw vecTcpStorageLaws).as_ref a.clientRow0.send_buffer.storage
    change ok a.clientRow0.send_buffer.storage.slice = ok ((bufLaw vecTcpStorageLaws).view a.clientRow0.send_buffer.storage) at hAs
    rw [← Library.ok_inj hAs]; exact a.clientEst.sendBufCap
  have hCliRingWf : RingWf (bufLaw vecTcpStorageLaws) a.clientRow0.send_buffer := by
    refine ⟨by rw [hCliSendCap]; scalar_tac,
      by rw [hCliSendCap, a.clientEst.sendBufLen]; decide,
      fun _ => by rw [hCliSendCap, a.clientEst.sendBufStart]; decide,
      fun h0 => by rw [hCliSendCap] at h0; omega⟩
  have hCliFits : loopbackEchoPayload.length ≤
      ((bufLaw vecTcpStorageLaws).view a.clientRow0.send_buffer.storage).length -
        a.clientRow0.send_buffer.len.val := by
    rw [loopbackEchoPayload_len, a.clientEst.sendBufLen, hCliSendCap]; decide
  have hCliLim : a.clientRow0.incarnation.send.una.val +
      ((bufLaw vecTcpStorageLaws).view a.clientRow0.send_buffer.storage).length + 4 +
      seq.CYCLE.val < seq.LIMIT.val := by
    rw [a.clientEst.sendUna, hCliSendCap]; exact a.clientEst.seqBound
  obtain ⟨tsCliSend, cliNext, hCliSend0, hCliRow1, _⟩ :=
    tcpSockets_send_slice_ready (tcp := vecTcpSocketsMemory) vecTcpStorageLaws
      a.lookupClient (by rw [a.hostRows]; exact loopbackTcpRowsOf_row1 _ _ _)
      a.tcpRoomGiven (Or.inl a.clientEst.state) a.clientEst.sendFin a.clientEst.orphaned hCliRingWf
      (by rw [loopbackEchoPayload_len]; decide) hCliFits hCliLim
  rw [loopbackEchoPayload_len_usize] at hCliSend0
  have hCliNextEq : cliNext = w.clientRowQueued := by
    obtain ⟨wireSockets, wireSend, wireRow⟩ := w.clientSendRun
    have sameSockets : tsCliSend = wireSockets :=
      (Prod.mk.inj (Library.ok_inj (hCliSend0.symm.trans wireSend))).2
    rw [sameSockets] at hCliRow1
    exact Option.some.inj (Library.ok_inj (hCliRow1.symm.trans wireRow))
  -- Also reconstruct exact host of tsCliSend
  have hTsCliSendEq : tsCliSend =
      { a.ss0.tcp with
        host := { a.ss0.tcp.host with
          text_untimed := a.ss0.tcp.host.text_untimed || TcpEffect.textUntimed w.clientRowQueued
          rows := loopbackTcpRowsOf a.serverRow0 w.clientRowQueued tail.extraRow },
        due_at := 0#u64, input := true, touched := true, room_given := false } := by
    have hSendEq := hCliSend0
    unfold sockets.tcp_data.TcpSockets.send_slice at hSendEq
    rw [a.lookupClient, Std.bind_ok] at hSendEq; dsimp only at hSendEq
    simp only [a.tcpRoomGiven, Bool.false_eq_true, ↓reduceIte, Std.bind_ok] at hSendEq
    unfold stream.Tcp.write_send_at at hSendEq
    obtain ⟨put1, hMut1, hPut1⟩ := loopbackTcpRowsOf_row_mut1 a.serverRow0 a.clientRow0 tail.extraRow
    have hMut1' : vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
        (loopbackTcpRowsOf a.serverRow0 a.clientRow0 tail.extraRow) 1#usize = ok (some a.clientRow0, put1) := hMut1
    rw [a.hostRows, hMut1', Std.bind_ok, Std.uncurry_apply_pair] at hSendEq
    have hNotRef : user.Conn.send_refusal a.clientRow0 = ok none := by
      unfold user.Conn.send_refusal; simp [a.clientEst.state, a.clientEst.sendFin]
    obtain ⟨past, hLimR, hLimI⟩ := TcpLayerTopDataUser.user_send_past_limit_spec eRef eMut
      (bufLaw vecTcpStorageLaws) a.clientRow0
    have := hLimI.2 hCliLim; subst past
    have hLimR' : user.Conn.send_past_limit
        vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
        vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
        vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
        vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
        a.clientRow0 = ok false := hLimR
    obtain ⟨wrote, ring', hWr, _, _, hCnt, _, _, _, _⟩ :=
      ring_write_spec (bufLaw vecTcpStorageLaws) a.clientRow0.send_buffer loopbackEchoPayload hCliRingWf
    have hW6 : wrote = 6#usize := UScalar.eq_of_val_eq (hCnt.trans (min_eq_left hCliFits))
    subst wrote
    have hWr' : ring.Ring.write
        vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
        vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
        a.clientRow0.send_buffer loopbackEchoPayload = ok (6#usize, ring') := hWr
    dsimp only at hSendEq
    rw [ite_eq_right (Bool.eq_false_iff.mp a.clientEst.orphaned)] at hSendEq
    rw [hNotRef, Std.bind_ok] at hSendEq; dsimp only at hSendEq
    rw [hLimR', Std.bind_ok] at hSendEq
    simp only [Bool.false_eq_true, ↓reduceIte] at hSendEq
    rw [hWr', Std.bind_ok, Std.uncurry_apply_pair, ite_eq_left (by decide : (6#usize : Usize) > 0#usize),
      TcpEffect.text_untimed_eq, Std.bind_ok, TcpLayerStepClock.step_clock_eq,
      effNow_idle (by rw [a.tcpNow, a.hostClock]), Std.bind_ok,
      Std.uncurry_apply_pair, TcpLayerStepClock.stepped_eq, effNow_idle (by rw [a.tcpNow, a.hostClock]), Std.bind_ok,
      Std.uncurry_apply_pair] at hSendEq
    dsimp only at hSendEq
    rw [ite_eq_left (by decide : (6#usize : Usize) > 0#usize)] at hSendEq
    simp only [sockets.tcp.TcpSockets.mark_input, Std.bind_ok] at hSendEq
    have hTsEq := (Prod.mk.inj (Library.ok_inj hSendEq)).2.symm
    have hRingEq : ({ a.clientRow0 with owes := true, send_buffer := ring' } : LoopbackTcpRow) =
        w.clientRowQueued := by
      rw [hTsEq] at hCliRow1
      change tcpRows.row (put1 (some { a.clientRow0 with owes := true, send_buffer := ring' })) 1#usize =
        ok (some cliNext) at hCliRow1
      rw [hPut1, loopbackTcpRowsOf_row1] at hCliRow1
      exact (Option.some.inj (Library.ok_inj hCliRow1)).trans hCliNextEq
    rw [hTsEq, hRingEq, hPut1]
  let ssCliSend : AppVecSockets := { a.ss0 with tcp := tsCliSend }
  have hCountNz : a.ss0.tcp.count ≠ 0#usize := by
    rw [a.tcpCount]; cases tail <;> (intro h; cases h)
  -- 2. First echo poll: empty RX, emits 46-byte IPv4+TCP PSH|ACK carrying b"hello\n"
  let ssCliSendPull : AppVecSockets := { tableClocked ssCliSend 0#u64 with udp_quiet := true }
  have hPull1 := bare_ip_loopback_pull_phase_quiet a.iface0 (tableClocked ssCliSend 0#u64) a.quiet0
    (by show tsCliSend.host.reports_owed = false; rw [hTsCliSendEq]; exact a.hostReportsOwed)
    a.udpSendErr a.udpCount
  let ss1 : AppVecSockets :=
    { ssCliSendPull with
      tcp := { ssCliSendPull.tcp with
        host := w.host1After, now := 0#u64, input := false,
        touched := false, called := false, reported := false }
      arrived_changed := false }
  have hFin1Poll := finish_egress_poll_no_pending
    { ssCliSendPull with tcp := { ssCliSendPull.tcp with host := w.host1After, now := 0#u64, input := false, touched := true } }
    rfl (by rw [show ssCliSendPull.tcp = { tsCliSend with now := 0#u64 } from rfl, hTsCliSendEq])
    (by rw [show ssCliSendPull.tcp = { tsCliSend with now := 0#u64 } from rfl, hTsCliSendEq]; exact a.tcpPending)
  obtain ⟨ip1, f1, d1, hFin1, hQ1, hF1Len, hEnc1, hIhl1, hTot1, hTos1, _, _, hMf1, hOff1, _, hPr1, hSrc1, hDst1, _, hPay1⟩ :=
    bare_ip_loopback_egress_one_tcp_frame_multi a.iface0 ssCliSendPull ss1
      w.host1Prep w.host1After a.serverRow0 w.clientRowSent tail.extraRow
      loopbackData26IpSend 26#usize 46#usize w.clientDataSegBytes false _
      a.quiet0 (by rw [show ssCliSendPull.tcp = { tsCliSend with now := 0#u64 } from rfl, hTsCliSendEq])
      rfl rfl (by simp [loopbackData26IpSend]) rfl rfl (by decide) (by decide)
      (StackDifftest.usize_add_eq 20#usize 26#usize 46#usize rfl) (by decide)
      (w.poll1Prep ssCliSendPull.tcp.host (by rw [show ssCliSendPull.tcp = { tsCliSend with now := 0#u64 } from rfl, hTsCliSendEq]))
      w.poll1Emit w.host1Rows w.host1Owed w.host1Def w.host1Rep w.poll1Quiet hFin1Poll
  let iface1 : iface.InterfaceOf R0 MB0 := { a.iface0 with stack := { a.iface0.stack with ip := ip1, turn := .Second } }
  have hPull1b := bare_ip_loopback_pull_phase_quiet a.iface0 ssCliSendPull a.quiet0
    (by rw [show ssCliSendPull.tcp = { tsCliSend with now := 0#u64 } from rfl, hTsCliSendEq]; exact a.hostReportsOwed) a.udpSendErr a.udpCount
  have hPoll1 := bare_ip_loopback_poll_synced a.iface0 a.iface0 a.iface0 iface1
    ⟨[], none⟩ ⟨[], none⟩ ⟨[f1], none⟩ ssCliSend ssCliSendPull ssCliSendPull ssCliSendPull ss1 false true .SocketStateChanged
    a.quiet0 a.iface0Now a.iface0Changed a.ss0ConfigGen
    (by show tsCliSend.host.micros = 0#u64; rw [hTsCliSendEq]; exact a.hostMicros)
    hPull1 (bare_ip_loopback_receive_empty a.iface0 ssCliSendPull) hPull1b hFin1
  -- 3. Second echo poll: delivers clientDataFrame to server row 0, emits 40-byte server ACK
  have hRecv2 := bare_ip_loopback_receive_one_tcp_frame iface1 (tableClocked ss1 0#u64) f1 d1 (.Row 0#usize) w.host2Rx hQ1
    (by rw [show ss1.tcp.count = tsCliSend.count from rfl, hTsCliSendEq]; exact hCountNz)
    (by rw [hF1Len]; decide) (by rw [hF1Len]; decide)
    hEnc1 hIhl1 (by rw [hTot1, hF1Len]) hTos1 hMf1 hOff1 hPr1 hSrc1 hDst1
    (fun seg hVal => by
      rw [show ss1.tcp.host = w.host1After from rfl, w.host1Mtu]
      exact w.poll2Take seg (loopback_take_from_frame f1 d1 w.clientDataSegBytes hEnc1 hIhl1 hPay1 seg hVal))
  let ss2Rx : AppVecSockets :=
    { ss1 with
      tcp := { ss1.tcp with host := w.host2Rx, now := 0#u64, due_at := 0#u64, input := true, touched := true },
      arrived_changed := true }
  have hPull2 := bare_ip_loopback_pull_phase_quiet iface1 ss2Rx hQ1 w.host2RxRep a.udpSendErr a.udpCount
  let ss2Pull : AppVecSockets := { ss2Rx with udp_quiet := true }
  let ss2 : AppVecSockets :=
    { ss2Pull with
      tcp := { ss2Pull.tcp with
        host := w.host2After, now := 0#u64, input := false,
        touched := false, called := false, reported := false }
      arrived_changed := false }
  have hFin2Poll := finish_egress_poll_no_pending
    { ss2Pull with tcp := { ss2Pull.tcp with host := w.host2After, now := 0#u64, input := false, touched := true } }
    rfl (by show tsCliSend.room_given = false; rw [hTsCliSendEq])
    (by show tsCliSend.pending = false; rw [hTsCliSendEq]; exact a.tcpPending)
  obtain ⟨ip2, f2, d2, hFin2, hQ2, hF2Len, hEnc2, hIhl2, hTot2, hTos2, _, _, hMf2, hOff2, _, hPr2, hSrc2, hDst2, _, hPay2⟩ :=
    bare_ip_loopback_egress_one_tcp_frame_multi iface1 ss2Pull ss2
      w.host2Prep w.host2After w.serverRowRx w.clientRowSent tail.extraRow
      loopbackHdr20IpSend 20#usize 40#usize w.serverAckSegBytes true _
      hQ1 rfl rfl rfl (by simp [loopbackHdr20IpSend]) rfl rfl (by decide) (by decide)
      (StackDifftest.usize_add_eq 20#usize 20#usize 40#usize rfl) (by decide)
      w.poll2Prep w.poll2Emit w.host2Rows w.host2Owed w.host2Def w.host2Rep w.poll2Quiet hFin2Poll
  let iface2 : iface.InterfaceOf R0 MB0 := { iface1 with stack := { iface1.stack with ip := ip2, turn := .Second } }
  have hPrePull2 : iface.InterfaceOf.pull_phase vecTcpSocketsMemory udpSockMem iface1 ss1 = ok (true, iface1, ss1) :=
    bare_ip_loopback_pull_phase_quiet iface1 ss1 hQ1 w.host1Rep a.udpSendErr a.udpCount
  have hPoll2 := bare_ip_loopback_poll_synced iface1 iface1 iface1 iface2
    ⟨[f1], none⟩ ⟨[], none⟩ ⟨[f2], none⟩ ss1 _ ss2Rx ss2Pull ss2 true true .SocketStateChanged
    hQ1 a.iface0Now a.iface0Changed a.ss0ConfigGen w.host1Micros hPrePull2 hRecv2 hPull2 hFin2
  -- 4. Server README path: peek_slice + send_slice + consume (+ past-first-run refusal)
  have hEnt2 : ss2.tcp.entries = a.ss0.tcp.entries := by show tsCliSend.entries = _; rw [hTsCliSendEq]
  have hSet2 : ss2.tcp.set = a.ss0.tcp.set := by show tsCliSend.set = _; rw [hTsCliSendEq]
  have hLookAcc2 : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss2.tcp a.hAccepted = ok (.Ok 0#usize) :=
    row_of_of_same_entries hEnt2 a.lookupAccepted
  have hNmAcc2 : sockets.tcp_data.TcpSockets.recv_name vecTcpSocketsMemory ss2.tcp 0#usize =
      ok (.Ok { row := 0#usize, generation := a.serverRow0.generation }) :=
    recv_name_of_same_entries hEnt2 a.recvNameAccepted
  obtain ⟨emptySrv, hEmptySrvLen, hSrvReadable⟩ := w.serverRxReadable
  have hFresh2 : LoopbackNoneShown ss2.tcp := a.noneShown.of_same hEnt2
  let ssShown : AppVecSockets := { ss2 with tcp := loopbackShown ss2.tcp 6#usize }
  have hLookShown : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ssShown.tcp a.hAccepted = ok (.Ok 0#usize) :=
    (loopbackShown_row_of hNmAcc2 6#usize a.hAccepted).trans hLookAcc2
  have hNmShown := loopbackShown_recv_name hNmAcc2 6#usize
  have hShown := loopbackShown_shown_at hNmAcc2 6#usize
  have hSmall : loopbackEchoPayload.length + emptySrv.length ≤ Usize.max := by
    rw [loopbackEchoPayload_len, hEmptySrvLen]; scalar_tac
  obtain ⟨peekOut, hSrvPeek, hPeekBytes, _⟩ := tcpSockets_peek_slice_single_run (after := ssShown.tcp)
    (tcp := vecTcpSocketsMemory) (scratch := scratch) hLookAcc2 hNmAcc2 hSrvReadable
    (by rw [loopbackEchoPayload_len]; decide) hEmptySrvLen (by rw [loopbackEchoPayload_len]; exact hScratchFits)
    (hFresh2.shown_at _) (by rw [loopbackEchoPayload_len_usize]; decide)
    (by rw [loopbackEchoPayload_len_usize]; exact loopbackShown_written ss2.tcp 6#usize)
  rw [loopbackEchoPayload_len_usize] at hSrvPeek
  rw [loopbackEchoPayload_len] at hPeekBytes
  have hConsumePast : sockets.tcp_data.TcpSockets.consume vecTcpSocketsMemory ssShown.tcp a.hAccepted 7#usize =
      ok (.Err .InvalidCount, ssShown.tcp) :=
    StackEffect.tcpSockets_consume_effect.mpr (.tooMany hLookShown hNmShown hSrvReadable hSmall hShown (by
      rw [StackEffect.TcpGiven, loopbackEchoPayload_len, hEmptySrvLen]
      decide))
  obtain ⟨tsSrvSend, srvRowSend, hSrvSend0, hSrvSendRow0, _, _, _, _, _,
      _, _, _, _, hSrvSendRoom⟩ :=
    tcpSockets_send_slice_ready (tcp := vecTcpSocketsMemory) vecTcpStorageLaws
      hLookShown (by show tcpRows.row w.host2After.rows 0#usize = _; rw [w.host2Rows]; exact loopbackTcpRowsOf_row0 _ _ _)
      (by show tsCliSend.room_given = false; rw [hTsCliSendEq])
      (Or.inl w.serverRxEst) w.serverRxNoFin w.serverRxNotOrph w.serverRxSendRing
      (by rw [loopbackEchoPayload_len]; decide)
      (by rw [loopbackEchoPayload_len]; exact w.serverRxSendRoom) w.serverRxSendLimit
  rw [loopbackEchoPayload_len_usize] at hSrvSend0
  have ⟨hSrvSendEq, hSrvSendRep⟩ : (tsSrvSend.entries = ssShown.tcp.entries ∧ tsSrvSend.set = ss2.tcp.set ∧
      tsSrvSend.count = ss2.tcp.count ∧ tsSrvSend.pending = ss2.tcp.pending ∧
      tsSrvSend.host.device_mtu = 1500#u32 ∧
      srvRowSend = { w.serverRowRx with owes := true, send_buffer := srvRowSend.send_buffer }) ∧
      tsSrvSend.host.reports_owed = false := by
    have hEq := hSrvSend0
    unfold sockets.tcp_data.TcpSockets.send_slice at hEq
    rw [hLookShown, Std.bind_ok] at hEq; dsimp only at hEq
    have hR2 : ssShown.tcp.room_given = false := by show tsCliSend.room_given = false; rw [hTsCliSendEq]
    simp only [hR2, Bool.false_eq_true, ↓reduceIte, Std.bind_ok] at hEq
    unfold stream.Tcp.write_send_at at hEq
    obtain ⟨put0, hMut0, hPut0⟩ := loopbackTcpRowsOf_row_mut0 w.serverRowRx w.clientRowSent tail.extraRow
    have hMut0' : vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
        (loopbackTcpRowsOf w.serverRowRx w.clientRowSent tail.extraRow) 0#usize = ok (some w.serverRowRx, put0) := hMut0
    rw [show ssShown.tcp.host = w.host2After from rfl, w.host2Rows, hMut0', Std.bind_ok, Std.uncurry_apply_pair] at hEq
    have hNotRef : user.Conn.send_refusal w.serverRowRx = ok none := by
      unfold user.Conn.send_refusal; simp [w.serverRxEst, w.serverRxNoFin]
    obtain ⟨past, hLimR, hLimI⟩ := TcpLayerTopDataUser.user_send_past_limit_spec eRef eMut
      (bufLaw vecTcpStorageLaws) w.serverRowRx
    have := hLimI.2 w.serverRxSendLimit; subst past
    have hLimR' : user.Conn.send_past_limit
        vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
        vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
        vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
        vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
        w.serverRowRx = ok false := hLimR
    obtain ⟨wrote, ring', hWr, _, _, hCnt, _, _, _, _⟩ :=
      ring_write_spec (bufLaw vecTcpStorageLaws) w.serverRowRx.send_buffer loopbackEchoPayload w.serverRxSendRing
    have hW6 : wrote = 6#usize := UScalar.eq_of_val_eq (hCnt.trans (min_eq_left (by rw [loopbackEchoPayload_len]; exact w.serverRxSendRoom)))
    subst wrote
    have hWr' : ring.Ring.write
        vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
        vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
        w.serverRowRx.send_buffer loopbackEchoPayload = ok (6#usize, ring') := hWr
    dsimp only at hEq
    rw [ite_eq_right (Bool.eq_false_iff.mp w.serverRxNotOrph), hNotRef, Std.bind_ok] at hEq; dsimp only at hEq
    rw [hLimR', Std.bind_ok] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
    rw [hWr', Std.bind_ok, Std.uncurry_apply_pair, ite_eq_left (by decide : (6#usize : Usize) > 0#usize),
      TcpEffect.text_untimed_eq, Std.bind_ok, TcpLayerStepClock.step_clock_eq, Std.bind_ok, Std.uncurry_apply_pair,
      TcpLayerStepClock.stepped_eq,
      Std.bind_ok, Std.uncurry_apply_pair] at hEq; dsimp only at hEq
    rw [ite_eq_left (by decide : (6#usize : Usize) > 0#usize)] at hEq
    simp only [sockets.tcp.TcpSockets.mark_input, Std.bind_ok] at hEq
    have hTsEq := (Prod.mk.inj (Library.ok_inj hEq)).2.symm
    refine ⟨⟨by rw [hTsEq], by rw [hTsEq]; rfl, by rw [hTsEq]; rfl, by rw [hTsEq]; rfl,
      by rw [hTsEq]; exact w.host2Mtu, ?_⟩, by rw [hTsEq]; exact w.host2Rep⟩
    rw [hTsEq] at hSrvSendRow0
    change tcpRows.row (put0 (some { w.serverRowRx with owes := true, send_buffer := ring' })) 0#usize =
      ok (some srvRowSend) at hSrvSendRow0
    rw [hPut0, loopbackTcpRowsOf_row0] at hSrvSendRow0
    have hR := Option.some.inj (Library.ok_inj hSrvSendRow0)
    rw [← hR]
  have hLookAccSrv : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory tsSrvSend a.hAccepted = ok (.Ok 0#usize) :=
    row_of_of_same_entries hSrvSendEq.1 hLookShown
  have hNmAccSrv : sockets.tcp_data.TcpSockets.recv_name vecTcpSocketsMemory tsSrvSend 0#usize =
      ok (.Ok { row := 0#usize, generation := a.serverRow0.generation }) :=
    recv_name_of_same_entries hSrvSendEq.1 hNmShown
  have hSrvSendReadable : stream.Tcp.readable vecTcpMemory tsSrvSend.host
      { row := 0#usize, generation := a.serverRow0.generation } = ok (loopbackEchoPayload, emptySrv) := by
    unfold stream.Tcp.readable stream.Tcp.named at hSrvReadable ⊢
    rw [w.host2Rows, loopbackTcpRowsOf_row0, Std.bind_ok] at hSrvReadable
    have nativeRead : tcpRows.row tsSrvSend.host.rows 0#usize = ok (some srvRowSend) := hSrvSendRow0
    rw [nativeRead, Std.bind_ok, hSrvSendEq.2.2.2.2.2]
    simpa [conn.Conn.matches_name, stream.ready_of, user.Conn.readable, w.serverRxEst, w.serverRxNotOrph,
      w.serverRxGen] using hSrvReadable
  have hSrvSendOwner : TcpEffect.ownsName srvRowSend a.serverRow0.generation := by
    rw [hSrvSendEq.2.2.2.2.2]
    exact ⟨w.serverRxGen, w.serverRxNotOrph⟩
  obtain ⟨hostCons, hHostCons, hSrvCons⟩ := tcpSockets_consume_ready_prefix
    (tcp := vecTcpSocketsMemory) (count := 6#usize) vecTcpStorageLaws hLookAccSrv hNmAccSrv hSrvSendReadable hSrvSendRow0
    hSrvSendOwner hSmall
    ((StackEffect.tcpSockets_shown_at_entries (one := ssShown.tcp) hSrvSendEq.1).trans hShown)
    (loopbackShown_taken hNmAcc2 6#usize hFresh2 hSrvSendEq.1)
    (by decide : 0 < (6#usize : Usize).val) (by rw [loopbackEchoPayload_len]; decide)
    (by rw [hSrvSendEq.2.2.2.2.2, w.serverRxRecvLen])
    (by rw [hSrvSendEq.2.2.2.2.2]; exact w.serverRxRecvRing)
    (by rw [hSrvSendEq.2.2.2.2.2]; exact w.serverRxWinBound)
    (fun _ => by rw [hSrvSendEq.2.2.2.2.2]; exact ⟨w.serverRxRecvShift, w.serverRxRecvNextLim⟩)
  -- Reconstruct exact host after consume from serverSendConsumeRun by determinism
  have hSs2TcpEq : ss2.tcp =
      { a.ss0.tcp with
        host := w.host2After, now := 0#u64, due_at := 0#u64,
        input := false, touched := false, called := false, reported := false, room_given := false } := by
    change { tsCliSend with
      host := w.host2After, now := 0#u64, due_at := 0#u64,
      input := false, touched := false, called := false, reported := false } = _
    rw [hTsCliSendEq]
  let tsSrvConsumed := { tsSrvSend with
    entries := ss2.tcp.entries, host := hostCons, due_at := 0#u64, input := true, touched := true }
  have hConsFields : tsSrvConsumed.entries = ss2.tcp.entries ∧ tsSrvConsumed.set = ss2.tcp.set ∧
      tsSrvConsumed.count = ss2.tcp.count ∧ tsSrvConsumed.pending = ss2.tcp.pending ∧
      tsSrvConsumed.room_given = false ∧ tsSrvConsumed.due_at = 0#u64 ∧
      tsSrvConsumed.host = w.hostSrvConsumed := by
    obtain ⟨wSend, wCons, hWSend, hWCons, hWHost⟩ := w.serverSendConsumeRun
    rw [← hSs2TcpEq] at hWSend
    obtain ⟨sendShown, sendEntries⟩ := tcpSockets_send_slice_entries hLookAcc2 (entries := ssShown.tcp.entries) hLookShown
      (by show tsCliSend.room_given = false; rw [hTsCliSendEq]) hWSend
    have hSameSend : tsSrvSend = { wSend with entries := ssShown.tcp.entries } :=
      (Library.ok_pair_inj (hSrvSend0.symm.trans sendShown)).2
    refine ⟨rfl, hSrvSendEq.2.1, hSrvSendEq.2.2.1, hSrvSendEq.2.2.2.1, hSrvSendRoom, rfl, ?_⟩
    rw [hSameSend] at hHostCons
    cases StackEffect.tcpSockets_consume_effect.mp hWCons with
    | zero _ _ none_ => exact absurd none_ (by decide)
    | taken row named _ _ _ _ _ _ called =>
      cases Library.ok_inj ((row_of_of_same_entries sendEntries hLookAcc2).symm.trans row)
      cases Library.ok_inj ((recv_name_of_same_entries sendEntries hNmAcc2).symm.trans named)
      exact (Library.ok_pair_inj (hHostCons.symm.trans called)).2.trans hWHost
  let ssSrvSend : AppVecSockets := { ss2 with tcp := tsSrvSend }
  let ssSrvConsumed : AppVecSockets := { ss2 with tcp := tsSrvConsumed }
  -- 5. Third echo poll: delivers serverAckFrame to client row 1, emits 46-byte echoed PSH|ACK
  have hRecv3 := bare_ip_loopback_receive_one_tcp_frame iface2 (tableClocked ssSrvConsumed 0#u64) f2 d2 (.Row 1#usize) w.host3Rx hQ2
    (by rw [show ssSrvConsumed.tcp.count = tsSrvConsumed.count from rfl, hConsFields.2.2.1,
      show ss2.tcp.count = tsCliSend.count from rfl, hTsCliSendEq]; exact hCountNz)
    (by rw [hF2Len]; decide) (by rw [hF2Len]; decide)
    hEnc2 hIhl2 (by rw [hTot2, hF2Len]) hTos2 hMf2 hOff2 hPr2 hSrc2 hDst2
    (fun seg hVal => by
      rw [show ssSrvConsumed.tcp.host = tsSrvConsumed.host from rfl, hConsFields.2.2.2.2.2.2]
      exact w.poll3Take seg (loopback_take_from_frame f2 d2 w.serverAckSegBytes hEnc2 hIhl2 hPay2 seg hVal))
  let ss3Rx : AppVecSockets :=
    { ssSrvConsumed with
      tcp := { ssSrvConsumed.tcp with host := w.host3Rx, now := 0#u64, due_at := 0#u64, input := true, touched := true },
      arrived_changed := true }
  have hPull3 := bare_ip_loopback_pull_phase_quiet iface2 ss3Rx hQ2 w.host3RxRep a.udpSendErr a.udpCount
  let ss3Pull : AppVecSockets := { ss3Rx with udp_quiet := true }
  let ss3 : AppVecSockets :=
    { ss3Pull with
      tcp := { ss3Pull.tcp with
        host := w.host3After, now := 0#u64, input := false,
        touched := false, called := false, reported := false }
      arrived_changed := false }
  have hFin3Poll := finish_egress_poll_no_pending
    { ss3Pull with tcp := { ss3Pull.tcp with host := w.host3After, now := 0#u64, input := false, touched := true } }
    rfl hConsFields.2.2.2.2.1
    (by rw [hConsFields.2.2.2.1]; show tsCliSend.pending = false; rw [hTsCliSendEq]; exact a.tcpPending)
  obtain ⟨ip3, f3, d3, hFin3, hQ3, hF3Len, hEnc3, hIhl3, hTot3, hTos3, _, _, hMf3, hOff3, _, hPr3, hSrc3, hDst3, _, hPay3⟩ :=
    bare_ip_loopback_egress_one_tcp_frame_multi iface2 ss3Pull ss3
      w.host3Prep w.host3After w.serverRowEchoSent w.clientRowAcked tail.extraRow
      loopbackData26IpSend 26#usize 46#usize w.serverEchoSegBytes true _
      hQ2 rfl rfl rfl (by simp [loopbackData26IpSend]) rfl rfl (by decide) (by decide)
      (StackDifftest.usize_add_eq 20#usize 26#usize 46#usize rfl) (by decide)
      w.poll3Prep w.poll3Emit w.host3Rows w.host3Owed w.host3Def w.host3Rep w.poll3Quiet hFin3Poll
  let iface3 : iface.InterfaceOf R0 MB0 := { iface2 with stack := { iface2.stack with ip := ip3, turn := .Second } }
  have hConsRep : tsSrvConsumed.host.reports_owed = false := by
    let stepped := TcpLayerStepClock.stepped tsSrvSend.host tsSrvSend.now
    have hSteppedEq := TcpLayerStepClock.stepped_eq tsSrvSend.host tsSrvSend.now
    obtain ⟨_, hostAfter, hNative, _, _, _, _, _, _, _, _, hRepEq, _⟩ :=
      TcpLayerTopDataUser.tcp_host_receive_spec vecTcpMemory vecTcpStorageLaws stepped
        (TcpLayerStepClock.effNow tsSrvSend.host tsSrvSend.now)
        { row := 0#usize, generation := a.serverRow0.generation } 6#usize
        (by
          intro c atRow
          have hRowStep : tcpRows.row stepped.rows 0#usize = ok (some srvRowSend) := by
            change tcpRows.row (TcpLayerStepClock.stepped tsSrvSend.host tsSrvSend.now).rows 0#usize = _
            rw [hSteppedEq]
            exact hSrvSendRow0
          have eq := Option.some.inj (Library.ok_inj (atRow.symm.trans hRowStep))
          subst c
          rw [hSrvSendEq.2.2.2.2.2]
          exact ⟨w.serverRxRecvRing, w.serverRxWinBound, fun _ => ⟨w.serverRxRecvShift, w.serverRxRecvNextLim⟩⟩)
    have hCallEq := hHostCons
    rw [TcpEffect.Tcp.host_call_eq, TcpLayerStepClock.step_clock_eq, Std.bind_ok, Std.uncurry_apply_pair] at hCallEq
    dsimp only at hCallEq
    have hHostAfterEq : hostAfter = tsSrvConsumed.host := (Prod.mk.inj (Library.ok_inj (hNative.symm.trans hCallEq))).2
    rw [← hHostAfterEq, hRepEq]
    change (TcpLayerStepClock.stepped tsSrvSend.host tsSrvSend.now).reports_owed = false
    rw [hSteppedEq]
    exact hSrvSendRep
  have hPrePull3 : iface.InterfaceOf.pull_phase vecTcpSocketsMemory udpSockMem iface2
      (tableClocked ssSrvConsumed 0#u64) = ok (true, iface2, tableClocked ssSrvConsumed 0#u64) :=
    bare_ip_loopback_pull_phase_quiet iface2 (tableClocked ssSrvConsumed 0#u64) hQ2 hConsRep
      a.udpSendErr a.udpCount
  have hPoll3 := bare_ip_loopback_poll_synced iface2 iface2 iface2 iface3
    ⟨[f2], none⟩ ⟨[], none⟩ ⟨[f3], none⟩ ssSrvConsumed _ ss3Rx ss3Pull ss3 true true .SocketStateChanged
    hQ2 a.iface0Now a.iface0Changed a.ss0ConfigGen
    ((congrArg (·.micros) hConsFields.2.2.2.2.2.2).trans w.hostSrvConsumedMicros) hPrePull3 hRecv3 hPull3 hFin3
  -- 6. Fourth echo poll: delivers serverEchoFrame to client row 1, emits 40-byte client ACK
  have hRecv4 := bare_ip_loopback_receive_one_tcp_frame iface3 (tableClocked ss3 0#u64) f3 d3 (.Row 1#usize) w.host4Rx hQ3
    (by show tsSrvConsumed.count ≠ 0#usize; rw [hConsFields.2.2.1]; show tsCliSend.count ≠ 0#usize; rw [hTsCliSendEq]; exact hCountNz)
    (by rw [hF3Len]; decide) (by rw [hF3Len]; decide)
    hEnc3 hIhl3 (by rw [hTot3, hF3Len]) hTos3 hMf3 hOff3 hPr3 hSrc3 hDst3
    (fun seg hVal => by
      rw [show ss3.tcp.host = w.host3After from rfl, w.host3Mtu]
      exact w.poll4Take seg (loopback_take_from_frame f3 d3 w.serverEchoSegBytes hEnc3 hIhl3 hPay3 seg hVal))
  let ss4Rx : AppVecSockets :=
    { ss3 with
      tcp := { ss3.tcp with host := w.host4Rx, now := 0#u64, due_at := 0#u64, input := true, touched := true },
      arrived_changed := true }
  have hPull4 := bare_ip_loopback_pull_phase_quiet iface3 ss4Rx hQ3 w.host4RxRep a.udpSendErr a.udpCount
  let ss4Pull : AppVecSockets := { ss4Rx with udp_quiet := true }
  let ss4 : AppVecSockets :=
    { ss4Pull with
      tcp := { ss4Pull.tcp with
        host := w.host4After, now := 0#u64, input := false,
        touched := false, called := false, reported := false }
      arrived_changed := false }
  have hFin4Poll := finish_egress_poll_no_pending
    { ss4Pull with tcp := { ss4Pull.tcp with host := w.host4After, now := 0#u64, input := false, touched := true } }
    rfl hConsFields.2.2.2.2.1
    (by rw [hConsFields.2.2.2.1]; show tsCliSend.pending = false; rw [hTsCliSendEq]; exact a.tcpPending)
  obtain ⟨ip4, f4, d4, hFin4, hQ4, hF4Len, hEnc4, hIhl4, hTot4, hTos4, _, _, hMf4, hOff4, _, hPr4, hSrc4, hDst4, _, hPay4⟩ :=
    bare_ip_loopback_egress_one_tcp_frame_multi iface3 ss4Pull ss4
      w.host4Prep w.host4After w.serverRowEchoSent w.clientRowRx tail.extraRow
      loopbackHdr20IpSend 20#usize 40#usize w.clientAckSegBytes true _
      hQ3 rfl rfl rfl (by simp [loopbackHdr20IpSend]) rfl rfl (by decide) (by decide)
      (StackDifftest.usize_add_eq 20#usize 20#usize 40#usize rfl) (by decide)
      w.poll4Prep w.poll4Emit w.host4Rows w.host4Owed w.host4Def w.host4Rep w.poll4Quiet hFin4Poll
  let iface4 : iface.InterfaceOf R0 MB0 := { iface3 with stack := { iface3.stack with ip := ip4, turn := .Second } }
  have hPrePull4 : iface.InterfaceOf.pull_phase vecTcpSocketsMemory udpSockMem iface3 ss3 = ok (true, iface3, ss3) :=
    bare_ip_loopback_pull_phase_quiet iface3 ss3 hQ3 w.host3Rep a.udpSendErr a.udpCount
  have hPoll4 := bare_ip_loopback_poll_synced iface3 iface3 iface3 iface4
    ⟨[f3], none⟩ ⟨[], none⟩ ⟨[f4], none⟩ ss3 _ ss4Rx ss4Pull ss4 true true .SocketStateChanged
    hQ3 a.iface0Now a.iface0Changed a.ss0ConfigGen w.host3Micros hPrePull4 hRecv4 hPull4 hFin4
  -- 7. Client native recv_slice returning exact 6 bytes b"hello\n" and clearing recv_buffer
  have hEnt4 : ss4.tcp.entries = a.ss0.tcp.entries := hConsFields.1.trans hEnt2
  have hSet4 : ss4.tcp.set = a.ss0.tcp.set := hConsFields.2.1.trans hSet2
  have hLookCli4 : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss4.tcp a.hClient = ok (.Ok 1#usize) :=
    row_of_of_same_entries hEnt4 a.lookupClient
  obtain ⟨emptyCli, hEmptyCliLen, hCliReady⟩ := w.clientRxReady
  obtain ⟨tsCliRead, clientOut', cliClearedRow, hCliRecv, hCliRecvBytes, hCliRecvLen, hCliClearedEq,
      hCliClearedRow1, _, _, hCliReadEnt, hCliReadSet, hCliReadCnt, _, hCliReadPend, hCliReadRoom, hCliReadHost⟩ :=
    tcpSockets_recv_slice_single_run_clear (tcp := vecTcpSocketsMemory) (out := clientOut) vecTcpStorageLaws vecTcpEntriesLawful
      hLookCli4 (by show tcpRows.row w.host4After.rows 1#usize = _; rw [w.host4Rows]; exact loopbackTcpRowsOf_row1 _ _ _)
      w.clientRxEst w.clientRxNotOrph hCliReady hEmptyCliLen
      (by rw [loopbackEchoPayload_len_usize, w.clientRxRecvLen]) w.clientRxEarlyEmpty w.clientRxColdRx
      (by rw [loopbackEchoPayload_len]; decide) (by rw [loopbackEchoPayload_len]; exact hOutFits) w.clientRxWinWide
  rw [loopbackEchoPayload_len_usize] at hCliRecv
  rw [loopbackEchoPayload_len] at hCliRecvBytes
  let ssCliRead : AppVecSockets := { ss4 with tcp := tsCliRead }
  have hCliReadHostEq : tsCliRead.host =
      { w.host4After with
        rows := loopbackTcpRowsOf w.serverRowEchoSent
          { w.clientRowRx with recv_buffer := { w.clientRowRx.recv_buffer with start := 0#usize, len := 0#usize } }
          tail.extraRow } := by
    rw [tcpCallClock, effNow_idle (by exact Nat.zero_le _)] at hCliReadHost
    apply hCliReadHost
    obtain ⟨put1, hMut1, hPut1⟩ := loopbackTcpRowsOf_row_mut1 w.serverRowEchoSent w.clientRowRx tail.extraRow
    refine ⟨put1, ?_, by rw [hCliClearedEq]; exact hPut1 _⟩
    show tcpRows.row_mut w.host4After.rows 1#usize = _; rw [w.host4Rows]; exact hMut1
  -- 8. Fifth echo poll: delivers clientAckFrame to server row 0, quiet egress
  have hRecv5 := bare_ip_loopback_receive_one_tcp_frame iface4 (tableClocked ssCliRead 0#u64) f4 d4 (.Row 0#usize) w.host5After hQ4
    (by rw [show ssCliRead.tcp.count = tsCliRead.count from rfl, hCliReadCnt]; show tsSrvConsumed.count ≠ 0#usize
        rw [hConsFields.2.2.1]; show tsCliSend.count ≠ 0#usize; rw [hTsCliSendEq]; exact hCountNz)
    (by rw [hF4Len]; decide) (by rw [hF4Len]; decide)
    hEnc4 hIhl4 (by rw [hTot4, hF4Len]) hTos4 hMf4 hOff4 hPr4 hSrc4 hDst4
    (fun seg hVal => by
      rw [show ssCliRead.tcp.host = tsCliRead.host from rfl, show tsCliRead.host.device_mtu = 1500#u32 by
        rw [hCliReadHostEq]; exact w.host4Mtu]
      exact w.poll5Take tsCliRead.host hCliReadHostEq seg
        (loopback_take_from_frame f4 d4 w.clientAckSegBytes hEnc4 hIhl4 hPay4 seg hVal))
  let ss5Rx : AppVecSockets :=
    { ssCliRead with
      tcp := { ssCliRead.tcp with host := w.host5After, now := 0#u64, due_at := 0#u64, input := true, touched := true },
      arrived_changed := true }
  have hPull5 := bare_ip_loopback_pull_phase_quiet iface4 ss5Rx hQ4 w.host5Rep a.udpSendErr a.udpCount
  let ss5Pull : AppVecSockets := { ss5Rx with udp_quiet := true }
  let ss5 : AppVecSockets :=
    { ss5Pull with
      tcp := { ss5Pull.tcp with
        now := 0#u64, input := false,
        touched := false, called := false, reported := false }
      arrived_changed := false }
  have hCliReadPendRoom : tsCliRead.pending = false ∧ tsCliRead.room_given = false := by
    refine ⟨?_, ?_⟩
    · rw [hCliReadPend]; show tsSrvConsumed.pending = false
      rw [hConsFields.2.2.2.1]; show tsCliSend.pending = false; rw [hTsCliSendEq]; exact a.tcpPending
    · rw [hCliReadRoom]; exact hConsFields.2.2.2.2.1
  have hFin5Poll := finish_egress_poll_no_pending
    { ss5Pull with tcp := { ss5Pull.tcp with now := 0#u64, input := false, touched := true } }
    rfl hCliReadPendRoom.2 hCliReadPendRoom.1
  have hFin5 := bare_ip_loopback_egress_quiet_multi iface4 ss5Pull ss5 _ hQ4 rfl rfl w.host5Rep w.poll5Quiet hFin5Poll
  have hPrePull5 : iface.InterfaceOf.pull_phase vecTcpSocketsMemory udpSockMem iface4
      (tableClocked ssCliRead 0#u64) = ok (true, iface4, tableClocked ssCliRead 0#u64) :=
    bare_ip_loopback_pull_phase_quiet iface4 (tableClocked ssCliRead 0#u64) hQ4
      (by show tsCliRead.host.reports_owed = false; rw [hCliReadHostEq]; exact w.host4Rep)
      a.udpSendErr a.udpCount
  have hPoll5 := bare_ip_loopback_poll_synced iface4 iface4 iface4 iface4
    ⟨[f4], none⟩ ⟨[], none⟩ ⟨[], none⟩ ssCliRead _ ss5Rx ss5Pull ss5 true true .SocketStateChanged
    hQ4 a.iface0Now a.iface0Changed a.ss0ConfigGen
    (by show tsCliRead.host.micros = 0#u64; rw [hCliReadHostEq]; exact w.host4Micros) hPrePull5 hRecv5 hPull5 hFin5
  have hEnt5 : ss5.tcp.entries = a.ss0.tcp.entries := (hCliReadEnt ((a.noneShown.of_same hEnt4).shown_at _)).trans hEnt4
  have hSet5 : ss5.tcp.set = a.ss0.tcp.set := hCliReadSet.trans hSet4
  have hCnt5 : ss5.tcp.count = a.ss0.tcp.count := by
    show tsCliRead.count = _; rw [hCliReadCnt]; show tsSrvConsumed.count = _
    rw [hConsFields.2.2.1]; show tsCliSend.count = _; rw [hTsCliSendEq]
  let echoAnchor : LoopbackTcpEstablishedPairAnchor serverPort clientPort tail := {
    iface0 := iface4, ss0 := ss5,
    serverRow0 := w.serverRowFinal, clientRow0 := w.clientRowFinal,
    serverEntry0 := a.serverEntry0, clientEntry0 := a.clientEntry0,
    hAccepted := a.hAccepted, hClient := a.hClient,
    serverSeq0 := w.serverSeq1, clientSeq0 := w.clientSeq1,
    portsNe := a.portsNe, quiet0 := hQ4,
    iface0Now := a.iface0Now, iface0Changed := a.iface0Changed,
    ss0ConfigGen := a.ss0ConfigGen,
    hostRows := w.host5Rows, hostClock := w.host5Clock, hostMtu := w.host5Mtu,
    hostOwedLen := w.host5Owed, hostDeferredMask := w.host5Def,
    hostPrepared := w.host5Prep, hostReportsOwed := w.host5Rep, hostCookieNone := w.host5CookieNone,
    hostMicros := w.host5Micros,
    tcpNow := rfl, tcpDueAt := rfl, tcpPending := hCliReadPendRoom.1,
    tcpRoomGiven := hCliReadPendRoom.2,
    tcpEntries := by rw [hEnt5]; exact a.tcpEntries,
    noneShown := a.noneShown.of_same hEnt5,
    tcpCount := by rw [hCnt5]; cases tail <;> exact a.tcpCount,
    udpCount := a.udpCount, udpSendErr := a.udpSendErr,
    serverEntryNamed := a.serverEntryNamed,
    serverEntryOpened := by rw [w.serverFinalGen]; exact a.serverEntryOpened,
    serverEntryGenLt := a.serverEntryGenLt,
    clientEntryNamed := a.clientEntryNamed,
    clientEntryOpened := by rw [w.clientFinalGen]; exact a.clientEntryOpened,
    hAcceptedRow := a.hAcceptedRow, hAcceptedTag := a.hAcceptedTag,
    hAcceptedTagOf := by rw [hSet5]; exact a.hAcceptedTagOf,
    hAcceptedTagNz := a.hAcceptedTagNz,
    hClientRow := a.hClientRow, hClientTag := a.hClientTag, hClientTagNz := a.hClientTagNz,
    serverEst := w.serverFinalEst, clientEst := w.clientFinalEst,
    lookupAccepted := row_of_of_same_entries hEnt5 a.lookupAccepted,
    lookupClient := row_of_of_same_entries hEnt5 a.lookupClient,
    recvNameAccepted := by rw [w.serverFinalGen]; exact recv_name_of_same_entries hEnt5 a.recvNameAccepted }
  exact ⟨{
    ssCliSend, ssShown, iface1, iface2, iface3, iface4, iface5 := iface4,
    ss1, ss2, ssSrvSend, ssSrvConsumed, ss3, ss4, ssCliRead, ss5,
    clientDataFrame := f1, serverAckFrame := f2, serverEchoFrame := f3, clientAckFrame := f4,
    d1, d2, d3, d4, peekOut, clientOut', echoAnchor,
    clientSendCall := hCliSend0, poll1 := hPoll1, poll2 := hPoll2,
    serverPeekCall := hSrvPeek, serverPeekBytes := hPeekBytes,
    serverConsumePastRefusal := hConsumePast,
    serverSendCall := hSrvSend0, serverConsumeCall := hSrvCons,
    poll3 := hPoll3, poll4 := hPoll4,
    clientRecvCall := hCliRecv, clientRecvBytes := hCliRecvBytes, clientRecvLen := hCliRecvLen,
    poll5 := hPoll5,
    frame1Enc := hEnc1, frame2Enc := hEnc2, frame3Enc := hEnc3, frame4Enc := hEnc4,
    echoAnchorIface := rfl, echoAnchorSs := rfl,
    echoAnchorAccepted := rfl, echoAnchorClient := rfl,
    echoAnchorServerSeq := w.serverSeq1Val, echoAnchorClientSeq := w.clientSeq1Val }⟩

/-- Intermediate `recv_slice` counterpart on the exact post-second-poll server state:
native `TcpSockets.recv_slice` on `hAccepted` returns `Ok 6#usize`, copies
exact `b"hello\n"` into `srvOut`, and clears server row `0`'s receive ring. -/
theorem bare_ip_loopback_tcp_server_recv_slice_counterpart
    {serverPort clientPort : U16} {tail : LoopbackListenerReplenishTail serverPort}
    (a : LoopbackTcpEstablishedPairAnchor serverPort clientPort tail)
    (w : LoopbackTcpEchoWireSteps a)
    (scratch clientOut srvOut : Slice U8)
    (out : BareIpLoopbackTcpEchoOutcome a scratch clientOut)
    (hSs2Host : out.ss2.tcp.host = w.host2After)
    (hSs2Look : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory out.ss2.tcp a.hAccepted = ok (.Ok 0#usize))
    (hSrvOutFits : 6 ≤ srvOut.length) :
    ∃ after srvOut' nextRow,
      sockets.tcp_data.TcpSockets.recv_slice vecTcpSocketsMemory out.ss2.tcp a.hAccepted srvOut =
        ok (.Ok 6#usize, after, srvOut') ∧
      srvOut'.val = loopbackEchoPayload.val ++ srvOut.val.drop 6 ∧
      srvOut'.length = srvOut.length ∧
      nextRow = { w.serverRowRx with recv_buffer := { w.serverRowRx.recv_buffer with start := 0#usize, len := 0#usize } } ∧
      tcpRows.row after.host.rows 0#usize = ok (some nextRow) := by
  obtain ⟨emptySrv, hEmptyLen, hSrvReady⟩ := w.serverRxReady
  obtain ⟨after, srvOut', nextRow, hRecv, hBytes, hLen, hNext, hRow0, _⟩ :=
    tcpSockets_recv_slice_single_run_clear (tcp := vecTcpSocketsMemory) (out := srvOut) vecTcpStorageLaws vecTcpEntriesLawful
      hSs2Look (by rw [hSs2Host, w.host2Rows]; exact loopbackTcpRowsOf_row0 _ _ _)
      w.serverRxEst w.serverRxNotOrph hSrvReady hEmptyLen
      (by rw [loopbackEchoPayload_len_usize, w.serverRxRecvLen]) w.serverRxEarlyEmpty w.serverRxColdRx
      (by rw [loopbackEchoPayload_len]; decide) (by rw [loopbackEchoPayload_len]; exact hSrvOutFits) w.serverRxWinWide
  rw [loopbackEchoPayload_len_usize] at hRecv
  rw [loopbackEchoPayload_len] at hBytes
  exact ⟨after, srvOut', nextRow, hRecv, hBytes, hLen, hNext, hRow0⟩

#print axioms bare_ip_loopback_tcp_echo_from_established
#print axioms bare_ip_loopback_tcp_server_recv_slice_counterpart

end StackGlue.Poll
