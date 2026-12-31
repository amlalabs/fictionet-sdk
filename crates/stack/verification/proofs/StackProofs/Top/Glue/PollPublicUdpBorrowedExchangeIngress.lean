import StackProofs.Top.Glue.TcpPullQuiet
import IpLayer.Top.RouteEnds
import StackProofs.Effect.Iface.Quiet
import StackProofs.Effect.TcpQuietWake
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeIngressIp
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeIngressUdp
import StackProofs.Top.Glue.BareIngress
import StackProofs.Top.Glue.SocketUdpArrival
import StackProofs.Effect.Iface.PollResultOf
import StackProofs.Effect.Sockets.FinishEgressPoll
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Tx.TcpFirst
import StackProofs.Effect.Tx.PrepareTcpIp

/-! # Poll 2: Borrowed bare-IP loopback UDP ingress and idle egress

Executes the second actual `InterfaceOf.poll` call on the configured bare-IP
loopback interface with `bareIpLoopbackDevice` holding the emitted frame
`⟨[pkt], none⟩` from Poll 1: runs `receive_frames` (`deliver_frame_ip` ->
`Link.arrive` -> `Ip.arrive` -> `v4.arrive` -> `SocketSet.arrive` -> `Udp.take`
delivering the exact datagram into row 1's receive queue and releasing the
loopback frame to `⟨[], none⟩`), followed by empty `pull_phase` and idle egress,
returning `PollResult.SocketStateChanged`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {im : _root_.Ip.Calls.IpMemory}

namespace StackGlue.Poll

local notation:max "wire" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private abbrev borrowUdpMem := borrowUdpMemory .Off
private abbrev borrowUdpSockMem := borrowUdpSocketsMemory .Off
private abbrev BorrowRow := Socket (Slice Meta) (Slice U8)
private abbrev bMetaRead := borrowUdpMem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev bPayRead := borrowUdpMem.coreconvertAsRefSelf_PayloadSliceU8Inst

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem thenOk2 {α β γ : Type} {run : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} {target : Result γ} (first : run = ok (a, b)) (rest : f a b = target) :
    (do let (x, y) ← run; f x y) = target := by
  rw [first, Std.bind_ok]; exact rest

private theorem thenOk4 {α β γ δ ε : Type} {run : Result (α × β × γ × δ)}
    {a : α} {b : β} {c : γ} {d : δ} {f : α → β → γ → δ → Result ε} {target : Result ε}
    (first : run = ok (a, b, c, d)) (rest : f a b c d = target) :
    (do let (w, x, y, z) ← run; f w x y z) = target := by
  rw [first, Std.bind_ok]; exact rest

private theorem borrow_poll2_finish_cycle
    (iface2 : ifaceOn! lm im) (sPull : AppBorrowSockets)
    (hLinkOwed : iface2.stack.link.owed_len = 0#usize)
    (hLinkUp : iface2.stack.link.owed_up_len = 0#usize)
    (hLinkDue : iface2.stack.link_due = core.num.U64.MAX)
    (hLastLe : iface2.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (hTurnFirst : iface2.stack.turn = .First)
    (lookups : iface2.stack.lookups = .Last)
    (hIcmp : iface2.stack.ip.host.icmp.len = 0#usize)
    (hR4 : iface2.stack.ip.host.routes4_len = 0#usize)
    (hR6 : iface2.stack.ip.host.routes6_len = 0#usize)
    (hPmtu4 : iface2.stack.ip.host.has_pmtu4 = false)
    (hPmtu6 : iface2.stack.ip.host.has_pmtu6 = false)
    (hWant : iface2.stack.ip.host.want_wake = core.num.U64.MAX)
    (hReasm : iface2.stack.ip.reasm.earliest = core.num.U64.MAX)
    (hTcpRows : sPull.tcp.host.rows = Slice.new _)
    (hTcpOwed : sPull.tcp.host.owed_len = 0#usize)
    (hTcpDef : sPull.tcp.host.deferred_mask = 0#u8)
    (hTcpPrep : sPull.tcp.host.prepared = .Nothing)
    (hTcpDue0 : sPull.tcp.due_at = 0#u64)
    (hTcpIn : sPull.tcp.input = false)
    (hTcpPend : sPull.tcp.pending = false)
    (hTcpCall : sPull.tcp.called = false)
    (hTcpRep : sPull.tcp.reported = false)
    (hTcpOwes : sPull.tcp.host.reports_owed = false)
    (hTcpRG : sPull.tcp.room_given = false)
    (hUdpLeaving : sPull.udp.leaving = 0#usize) :
    ∃ (iface3 : ifaceOn! lm im) (s₇ : AppBorrowSockets),
      iface.InterfaceOf.finish_frame_cycle true lm.mem im.mem bareIpLoopbackDevice borrowTcpSocketsMemory
        borrowUdpSockMem iface2 iface2.now ⟨[], none⟩ sPull true true =
        ok (.SocketStateChanged, iface3, ⟨[], none⟩, s₇) ∧
      s₇.udp = sPull.udp := by
  obtain ⟨link', _, hLinkShape, hLowerDrain⟩ := borrow_lower_drain_idle iface2.stack iface2.now
    ⟨[], none⟩ true hLinkOwed hLinkDue hLastLe hIcmp hR4 hR6 hReasm hWant hPmtu4 hPmtu6
  let iface3 : ifaceOn! lm im := { iface2 with local_turns := 0#u8, stack := { iface2.stack with link := link' } }
  let sReady : AppBorrowSockets := { sPull with tcp := { sPull.tcp with now := iface2.stack.last_now } }
  let sAfterTcp : AppBorrowSockets :=
    { sReady with tcp := { sReady.tcp with due_at := core.num.U64.MAX, touched := true } }
  have hDueReady : sockets.tcp.TcpSockets.egress_due borrowTcpSocketsMemory sReady.tcp
      iface2.stack.last_now = ok true := by
    unfold sockets.tcp.TcpSockets.egress_due
    have hZ : sReady.tcp.due_at = 0#u64 := hTcpDue0
    rw [hZ]; exact congrArg ok (decide_eq_true (Nat.zero_le _))
  have hTcpTurn : iface.egress.InterfaceOf.tcp_turn true lm.mem im.mem bareIpLoopbackDevice borrowTcpSocketsMemory
      borrowUdpSockMem iface3 iface2.now ⟨[], none⟩ sReady false true =
      ok (.Nothing, iface3, ⟨[], none⟩, sAfterTcp, true) := by
    have hPrep : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        borrowTcpMemory sReady.tcp.host iface3.stack.last_now = ok (none, sReady.tcp.host) :=
      borrow_tcp_prepare_empty sReady.tcp.host iface3.stack.last_now
        hTcpRows hTcpOwed hTcpDef hTcpPrep
    have hPrepTcpIp : tx.Stack.prepare_tcp_ip lm.mem im.mem borrowTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst
        iface3.stack sReady.tcp.host = ok (.None, iface3.stack, sReady.tcp.host) := by
      exact (StackEffect.Tx.PrepareTcpIp.idle hPrep).run
    have hTcpStep : iface.egress.InterfaceOf.tcp_step true lm.mem im.mem bareIpLoopbackDevice borrowTcpSocketsMemory
        borrowUdpSockMem iface3 iface2.now ⟨[], none⟩ sReady =
        ok (.Nothing, iface3, ⟨[], none⟩, sReady) := by
      unfold iface.egress.InterfaceOf.tcp_step
      rw [ite_eq_left rfl]
      exact thenOk hPrepTcpIp rfl
    have hLoop : iface.egress.InterfaceOf.tcp_turn_loop true lm.mem im.mem bareIpLoopbackDevice borrowTcpSocketsMemory
        borrowUdpSockMem sReady iface3 iface2.now ⟨[], none⟩ false false =
        ok (iface3, ⟨[], none⟩, sReady, false, .Nothing) := by
      rw [iface.egress.InterfaceOf.tcp_turn_loop]
      exact thenOk hTcpStep rfl
    have hQW : sockets.tcp.TcpSockets.quiet_wake borrowTcpSocketsMemory sReady.tcp =
        ok core.num.U64.MAX := by
      have hRows0 : borrowTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count sReady.tcp.host.rows =
          ok 0#usize := by
        change borrowTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count sPull.tcp.host.rows = ok 0#usize
        rw [hTcpRows]
        simp only [borrowTcpMemory, layer.Places.Blanket, layer.Rows.Blanket, layer.Rows.Blanket.count,
          core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
          Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
          Std.bind_ok]
        exact congrArg ok (UScalar.eq_of_val_eq (by simp [Slice.len, Slice.new]; rfl))
      rw [StackEffect.tcp_quiet_wake_eq]
      apply thenOk hRows0
      rw [ite_eq_left ⟨(by decide : (0#usize : Usize) ≤ 1#usize), hTcpDef⟩]
      exact borrow_tcp_wake_empty sReady.tcp.host hTcpRows hTcpOwed hTcpDef
    have hDone : sockets.tcp.TcpSockets.egress_done borrowTcpSocketsMemory sReady.tcp false =
        ok { sReady.tcp with due_at := core.num.U64.MAX, touched := true } := by
      unfold sockets.tcp.TcpSockets.egress_done
      have hInF : sReady.tcp.input = false := hTcpIn
      rw [hInF, ite_eq_right (by decide)]
      apply thenOk hQW
      exact congrArg ok (by simp [hInF])
    unfold iface.egress.InterfaceOf.tcp_turn
    apply thenOk hLoop
    apply thenOk hDone
    rfl
  have hTurn : iface.egress.InterfaceOf.turn true lm.mem im.mem bareIpLoopbackDevice borrowTcpSocketsMemory
      borrowUdpSockMem iface3 iface2.now ⟨[], none⟩ sReady (true, false) true =
      ok (.Nothing, iface3, ⟨[], none⟩, sAfterTcp, true) := by
    have hTcpFirst : tx.Stack.tcp_first lm.mem im.mem iface3.stack = ok true := by
      simp only [StackEffect.Tx.tcp_first_eq]; change (match iface2.stack.turn with | _ => _) = _; rw [hTurnFirst]
    unfold iface.egress.InterfaceOf.turn
    apply thenOk hTcpFirst
    rw [ite_eq_left rfl]
    apply thenOk (a := (iface3, ⟨[], none⟩, sAfterTcp, true, iface.Went.Nothing)) (by
      rw [ite_eq_left rfl]; exact thenOk hTcpTurn rfl)
    exact (show (if false then iface.egress.InterfaceOf.udp_turn true lm.mem im.mem bareIpLoopbackDevice borrowTcpSocketsMemory
        borrowUdpSockMem iface3 iface2.now ⟨[], none⟩ sAfterTcp false true
      else ok (.Nothing, iface3, ⟨[], none⟩, sAfterTcp, true)) = _ by
      rw [ite_eq_right (by decide)])
  have hRound : egressRound true true false bareIpLoopbackDevice iface2.now borrowTcpSocketsMemory
      borrowUdpSockMem ⟨iface3, ⟨[], none⟩, sPull⟩ true =
      ok (.stop ⟨iface3, ⟨[], none⟩, sAfterTcp⟩ true (.quiet false)) := by
    unfold egressRound egressRoundBody
    simp only [StackEffect.last_now_eq]
    apply thenOk (a := iface3.stack.last_now) rfl
    apply thenOk (a := true) (by rw [ite_eq_right (by decide)]; exact hDueReady)
    apply thenOk2 (a := sPull.udp) (b := false) rfl
    rw [ite_eq_left (by decide)]
    exact thenOk hTurn rfl
  have owes : StackEffect.owesNow iface3.stack = ok false :=
    StackEffect.owesNow_empty hIcmp (by rcases hLinkShape with rfl | ⟨_, rfl⟩ <;> exact hLinkUp)
  have hEgressUntil := egress_phase_of_run (driver := bareIpLoopbackDevice) (now := iface2.now)
    (tcp := borrowTcpSocketsMemory) (udp := borrowUdpSockMem)
    (isIp := true) (udpEmpty := true) (tcpIdle := false)
    (start := ⟨{ iface2 with local_turns := 0#u8 }, ⟨[], none⟩, sPull⟩) (before := true)
    ⟨_, _, _, _, .idle hIcmp (StackEffect.Tx.instant_lt_never hLastLe hReasm), .ready hLowerDrain (.stop hRound),
      thenOk (StackEffect.quiet_unasked (s := iface3) lookups owes _) rfl⟩
  let s₇ : AppBorrowSockets :=
    { sAfterTcp with
      tcp := { sAfterTcp.tcp with
        touched := false, called := false, reported := false, room_given := false }
      arrived_changed := false }
  have hFinishEgress : sockets.upper.SocketSet.finish_egress_poll borrowTcpSocketsMemory
      borrowUdpSockMem sAfterTcp = ok (sAfterTcp.arrived_changed, s₇) := by
    rw [StackEffect.socketSet_finish_egress_poll_unswept (ss := sAfterTcp) hUdpLeaving]
    unfold sockets.upper.SocketSet.finish_tcp_poll
    have hT : sAfterTcp.tcp.touched = true := rfl
    have hRG : sAfterTcp.tcp.room_given = false := hTcpRG
    have hP : sAfterTcp.tcp.pending = false := hTcpPend
    have hC : sAfterTcp.tcp.called = false := hTcpCall
    have hR : sAfterTcp.tcp.reported = false := hTcpRep
    rw [hT, ite_eq_left rfl]
    apply thenOk (a := (sAfterTcp.tcp.entries, sAfterTcp.tcp.epoch, false)) (by rw [hRG, ite_eq_right (by decide)])
    rw [hP, hC, hR]
    simp only [Bool.or_self, Bool.or_false]
    rfl
  have hEgressLoop : iface.egress.InterfaceOf.egress_loop true lm.mem im.mem bareIpLoopbackDevice
      borrowTcpSocketsMemory borrowUdpSockMem iface2 iface2.now ⟨[], none⟩ sPull true true =
      ok (true, iface3, ⟨[], none⟩, sAfterTcp) := by
    unfold iface.egress.InterfaceOf.egress_loop iface.egress.InterfaceOf.egress_with_udp iface.egress.InterfaceOf.egress_for_queues
    rw [ite_eq_left rfl]
    apply thenOk2 (a := (true, false)) (b := (iface3, ⟨[], none⟩, sAfterTcp)) hEgressUntil
    exact (show (if false = true then (do
        let (self2, device2, socket_set2) ←
          iface.egress.InterfaceOf.resume_egress true lm.mem im.mem bareIpLoopbackDevice borrowTcpSocketsMemory
            borrowUdpSockMem iface3 iface2.now ⟨[], none⟩ sAfterTcp
        ok (true, self2, device2, socket_set2))
      else ok (true, iface3, ⟨[], none⟩, sAfterTcp)) = _ from ite_eq_right (by decide))
  refine ⟨iface3, s₇, ?_, rfl⟩
  unfold iface.InterfaceOf.finish_frame_cycle
  simp only [StackEffect.poll_result_of_eq]
  apply thenOk4 hEgressLoop
  refine thenOk (StackEffect.last_now_eq _) ?_
  rw [end_egress_poll_quiet (ss := sAfterTcp) hTcpOwes (.inl hTcpDef)]
  apply thenOk2 hFinishEgress
  rw [ite_eq_left (Bool.true_or _), Std.bind_ok]

/-- Exact `Stack.deliver_frame_ip` on the emitted loopback frame: delivers the
datagram to row 1's receive queue and leaves `st` unchanged. -/
theorem borrow_deliver_frame_ip_loopback
    (st : stackOn! lm im) (s₆ : AppBorrowSockets) (rowA : BorrowRow)
    (pkt udpOut data : Slice U8) (portA portB : U16) (d : FictionetSpec.Ip.Ipv4Datagram)
    (hMed : st.link.medium = .Ip)
    (hRL : st.link.receive_limit = core.num.Usize.MAX)
    (hLDue : st.link.due = core.num.U64.MAX) (hLArp : st.link.arp_due = core.num.U64.MAX)
    (hStackDue : st.link_due = core.num.U64.MAX)
    (hLoop : st.ip.host.config.loopback = true)
    (hV4Len : st.ip.host.v4_len = 1#usize) (hV4Head : st.ip.host.v4.val[0]? = some bareIpLoopbackCidr)
    (hR4 : st.ip.host.routes4_len = 0#usize) (hR6 : st.ip.host.routes6_len = 0#usize)
    (hRows : s₆.udp.udp.rows =
      mkSlice [rowA, { concreteEmptySocket with port := portB, checked4 := .Held }] (by simp))
    (hRowAPort : rowA.port = portA) (hPortNe : portA ≠ portB) (hPortBNz : portB ≠ 0#u16)
    (hPktLen : pkt.length = 28 + data.length) (hUdpOutLen : udpOut.length = 8 + data.length)
    (hDrop20 : (wire pkt.val).drop 20 = wire udpOut.val) (hFit : data.length ≤ 1452)
    (hEnc : FictionetSpec.Ip.Ipv4Encodes d (wire pkt.val))
    (hIhl : d.header.ihl.toNat = 5) (hTot : d.header.totalLength.toNat = 28 + data.length)
    (hMf : d.header.mf = false) (hFrag : d.header.fragmentOffset.toNat = 0)
    (hProto : d.header.protocol.toNat = 17)
    (hSrc : d.header.src.toNat = bareIpLoopbackCidr.address.val)
    (hDst : d.header.dst.toNat = bareIpLoopbackCidr.address.val)
    (hUdpEnc : Udp.Encodes
      { addrs := .v4 (wire borrowedBareIpLoopbackOctets.val) (wire borrowedBareIpLoopbackOctets.val)
          (by decide) (by decide) }
      ⟨portA.val, portB.val, wire data.val⟩ (wire udpOut.val)) :
    ∃ (qRx1 : Queue (Slice Meta) (Slice U8)) (mRx : Meta) (metRx : Slice Meta) (payRx : Slice U8),
      let rowB1 : BorrowRow := { concreteEmptySocket with port := portB, checked4 := .Held, rx := qRx1 }
      let sRx : AppBorrowSockets :=
        { s₆ with udp := { s₆.udp with udp :=
            { s₆.udp.udp with rows := mkSlice [rowA, rowB1] (by simp) } } }
      Stack.deliver_frame_ip lm.mem im.mem (socketUpper borrowTcpSocketsMemory borrowUdpSockMem) st s₆ pkt =
        ok (st, sRx) ∧
      UdpQueue.View bMetaRead bPayRead qRx1 [mRx] metRx payRx ∧
      mRx.local = .V4 borrowedBareIpLoopbackOctets ∧
      mRx.remote = .V4 borrowedBareIpLoopbackOctets ∧
      mRx.port = portA ∧
      (∃ sp ck, mRx.entry = .Datagram sp ck 0#usize) ∧
      UdpQueue.octetsOf payRx.val mRx = data.val := by
  have hTotPkt : d.header.totalLength.toNat = pkt.length := by omega
  obtain ⟨_, _, _, _, _, _, _, _, _, hVer4⟩ :=
    borrow_v4_taken_ingress_loopback pkt d hEnc hIhl hTotPkt hMf hFrag hProto hSrc hDst
  obtain ⟨dg, hIpArr, hDgPkt, hDgEp, hDgSrcCls, hDgStart, hDgEnd, hDgSpec, hDgOut⟩ :=
    borrow_ip_arrive_loopback st.ip st.last_now pkt d hLoop hV4Len hV4Head hR4
      hEnc hIhl hTotPkt hMf hFrag hProto hSrc hDst
  obtain ⟨qRx1, mRx, metRx, payRx, hUdpTake, hRxView, hMRxLoc, hMRxRem, hMRxPort, hMRxEnt, hMRxOct⟩ :=
    borrow_udp_take_row1 s₆.udp.udp rowA dg pkt udpOut data portA portB hRows hRowAPort hPortNe
      hPortBNz hPktLen hUdpOutLen hDrop20 hFit hDgPkt hDgEp hDgSrcCls hDgStart hDgEnd hDgSpec
      hDgOut hUdpEnc
  let rowB1 : BorrowRow := { concreteEmptySocket with port := portB, checked4 := .Held, rx := qRx1 }
  let u1 : AppBorrowUdpState := { s₆.udp.udp with rows := mkSlice [rowA, rowB1] (by simp) }
  let sRx : AppBorrowSockets := { s₆ with udp := { s₆.udp with udp := u1 } }
  have hLinkArr :
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
        lm.mem st.link st.last_now { bytes := pkt } =
      ok (.Up (.Packet (.Ipv4 pkt .Unicast)), st.link) := by
    have hNotGt : ¬ pkt.len > st.link.receive_limit := by
      rw [hRL]; change ¬ Usize.max < pkt.len.val; scalar_tac
    rw [LinkEffect.arrive_ip_eq lm.mem st.link st.last_now (Machines.callNow st.last_now)
      { bytes := pkt } (Machines.call_time_eq _) hMed hNotGt]
    have hNonEmpty : core.slice.Slice.is_empty pkt = ok false := by
      simp [core.slice.Slice.is_empty, hPktLen]
    obtain ⟨b0, hb0, hb0v⟩ := Library.ok_of_spec (Slice.index_usize_spec pkt 0#usize (by change 0 < pkt.length; omega))
    obtain ⟨ver, hShr, hShrV, _⟩ := Library.ok_of_spec
      (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
    have hVerEq4 : ver = 4#u8 := by
      apply UScalar.eq_of_val_eq
      rw [hShrV, Nat.shiftRight_eq_div_pow]
      have hB0 : FictionetSpec.Ip.byteAt (wire pkt.val) 0 = b0.val := by
        unfold FictionetSpec.Ip.byteAt
        have hb0' : b0 = pkt.val[0]'(by change 0 < pkt.length; omega) := hb0v
        rw [List.getElem?_map, List.getElem?_eq_getElem (by change 0 < pkt.length; omega),
          Option.map_some, hb0']; rfl
      rw [← hB0]; exact hVer4
    rw [hVerEq4] at hShr
    unfold fictionet_layer_link.arrive_ip fictionet_layer_link.input_of
    apply thenOk (a := fictionet_core.layer.Arrival.Up (.Packet (.Ipv4 pkt .Unicast))) (by
      apply thenOk hNonEmpty
      rw [ite_eq_right (by decide)]
      apply thenOk hb0
      apply thenOk hShr
      dsimp only
      rw [ite_eq_left rfl, Std.bind_ok]
      rfl)
    cases hL : st.link; simp only [hL] at hMed; subst hMed; rfl
  have hUpperArr : (socketUpper borrowTcpSocketsMemory borrowUdpSockMem).arrive
      s₆ st.last_now (.Upward (.Transport PROTOCOL dg)) = ok (none, sRx) := by
    have hProtoRouted : fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted.protocol
        (.Upward (.Transport PROTOCOL dg) :
          fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
            (fictionet_interface_datagrams.Errored (Slice U8))) = ok PROTOCOL := rfl
    have hUdpArr :
        (fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
          borrowUdpSockMem.fictionet_layer_udpmemoryMemoryInst).arrive
          s₆.udp.udp st.last_now (.Upward (.Transport PROTOCOL dg)) = ok (.Done, u1) := hUdpTake
    exact socket_arrive_udp_eq borrowTcpSocketsMemory borrowUdpSockMem s₆ st.last_now
      (.Upward (.Transport PROTOCOL dg)) .Done u1 hProtoRouted hUdpArr
  have hDelivIp : deliver_ip_packet (socketUpper borrowTcpSocketsMemory borrowUdpSockMem) im.mem
      st.ip s₆ st.last_now (.Packet (.Ipv4 pkt .Unicast)) = ok (none, st.ip, sRx) := by
    unfold deliver_ip_packet
    apply thenOk (IpLayerTop.route_ends_none _ hR4 hR6 _)
    apply thenOk (a := s₆) rfl
    apply thenOk hIpArr
    apply thenOk (a := false) rfl
    apply thenOk hUpperArr
    apply thenOk (a := st.ip) rfl
    rw [ite_eq_right (by decide)]
  have hSyncDue : Stack.sync_link_due lm.mem im.mem st = ok st := by
    unfold Stack.sync_link_due
    rw [hLDue, hLArp, ite_eq_right (lt_irrefl _)]
    cases st; simp only at hStackDue; subst hStackDue; rfl
  refine ⟨qRx1, mRx, metRx, payRx, ?_, hRxView, hMRxLoc, hMRxRem, hMRxPort, hMRxEnt, hMRxOct⟩
  rw [deliver_frame_ip_eq _ st s₆ pkt hMed]
  unfold Stack.deliver_frame
  apply thenOk hLinkArr
  apply thenOk (a := (st, sRx)) (by apply thenOk hDelivIp; rfl)
  apply thenOk hSyncDue
  rfl

/-- Second `InterfaceOf.poll` call on the configured bare-IP loopback interface:
receives and delivers `pkt` from `bareIpLoopbackDevice` into row 1's receive
queue, empties `bareIpLoopbackDevice`, runs idle egress, and returns
`.SocketStateChanged`. -/
theorem borrowed_udp_loopback_poll2_ingress
    {iface1 iface2 : ifaceOn! lm im}
    {s₅ s₆ : AppBorrowSockets} {pkt udpOut data : Slice U8}
    {portA portB : U16} {d : FictionetSpec.Ip.Ipv4Datagram}
    (p1 : Poll1EgressOut iface1 iface2 s₅ s₆ pkt udpOut data portA portB d)
    (hPortNe : portA ≠ portB) (hPortBNz : portB ≠ 0#u16)
    (hFit : data.length ≤ 1452) :
    ∃ (iface3 : ifaceOn! lm im) (s₇ : AppBorrowSockets)
      (qTxEmpty qRx1 : Queue (Slice Meta) (Slice U8)) (mRx : Meta)
      (metRx : Slice Meta) (payRx : Slice U8),
      iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice borrowTcpSocketsMemory borrowUdpSockMem
        iface2 iface2.now ⟨[pkt], none⟩ s₆ =
        ok (.SocketStateChanged, iface3, ⟨[], none⟩, s₇) ∧
      s₇.udp.entries = s₅.udp.entries ∧
      s₇.udp.set = s₅.udp.set ∧
      s₇.udp.udp.rows = mkSlice
        [{ concreteEmptySocket with port := portA, checked4 := .Held, tx := qTxEmpty },
         { concreteEmptySocket with port := portB, checked4 := .Held, rx := qRx1 }] (by simp) ∧
      UdpQueue.View bMetaRead bPayRead qRx1 [mRx] metRx payRx ∧
      mRx.local = .V4 borrowedBareIpLoopbackOctets ∧
      mRx.remote = .V4 borrowedBareIpLoopbackOctets ∧
      mRx.port = portA ∧
      (∃ sp ck, mRx.entry = .Datagram sp ck 0#usize) ∧
      UdpQueue.octetsOf payRx.val mRx = data.val := by
  obtain ⟨qTxEmpty, hQEmptyLen, hRows6⟩ := p1.udpRows
  let rowA : BorrowRow := { concreteEmptySocket with port := portA, checked4 := .Held, tx := qTxEmpty }
  let s₆Pre : AppBorrowSockets := { clockedSockets s₆ iface2.stack.last_now iface2.clockMicros with udp_quiet := true }
  have hPrePull : iface.InterfaceOf.pull_phase lm.mem im.mem borrowTcpSocketsMemory borrowUdpSockMem iface2
      (clockedSockets s₆ iface2.stack.last_now iface2.clockMicros) =
      ok (true, iface2, s₆Pre) :=
    borrow_pull_phase_empty p1.linkOwedUpLen p1.stackLinkDue p1.lastNowLeMax
      p1.generationEq p1.tcpRepOwed p1.tcpDefMask hRows6 p1.udpSendErr hQEmptyLen rfl
  obtain ⟨qRx1, mRx, metRx, payRx, hDeliv, hRxView, hMRxLoc, hMRxRem, hMRxPort, hMRxEnt, hMRxOct⟩ :=
    borrow_deliver_frame_ip_loopback iface2.stack s₆Pre rowA pkt udpOut data portA portB d
      p1.mediumIp p1.receiveLimit p1.linkDue p1.linkArpDue p1.stackLinkDue
      (by rw [p1.ipConfig]; rfl) p1.ipV4Len p1.ipV4Head p1.ipRoutes4Len p1.ipRoutes6Len hRows6 rfl hPortNe hPortBNz
      p1.pktLen p1.udpOutLen p1.pktDrop20 hFit p1.ipEnc p1.ipIhl p1.ipTot p1.ipMf p1.ipFrag
      p1.ipProto p1.ipSrc p1.ipDst p1.udpEnc
  let rowB1 : BorrowRow := { concreteEmptySocket with port := portB, checked4 := .Held, rx := qRx1 }
  let uRx : AppBorrowUdpState := { s₆.udp.udp with rows := mkSlice [rowA, rowB1] (by simp) }
  let sPull : AppBorrowSockets := { s₆Pre with udp := { s₆.udp with udp := uRx } }
  have hRxRun : iface.ingress.InterfaceOf.receive_frames true false lm.mem im.mem bareIpLoopbackDevice
      borrowTcpSocketsMemory borrowUdpSockMem iface2 iface2.now ⟨[pkt], none⟩ s₆Pre =
      ok (true, iface2, ⟨[], none⟩, sPull) :=
    (receive_frames_loop_iff true false bareIpLoopbackDevice borrowTcpSocketsMemory borrowUdpSockMem
      iface2.now iface2 ⟨[pkt], none⟩ s₆Pre false _).mpr
      (.step rfl hDeliv rfl (.stop rfl))
  have hPullEmpty : iface.InterfaceOf.pull_phase lm.mem im.mem borrowTcpSocketsMemory borrowUdpSockMem iface2 sPull =
      ok (true, iface2, sPull) :=
    borrow_pull_phase_empty p1.linkOwedUpLen p1.stackLinkDue p1.lastNowLeMax
      p1.generationEq p1.tcpRepOwed p1.tcpDefMask rfl p1.udpSendErr hQEmptyLen rfl
  obtain ⟨iface3, s₇, hFinishCycle, hUdpEq7⟩ :=
    borrow_poll2_finish_cycle iface2 sPull p1.linkOwedLen p1.linkOwedUpLen p1.stackLinkDue p1.lastNowLeMax
      p1.turnFirst p1.lookups p1.ipIcmpLen p1.ipRoutes4Len p1.ipRoutes6Len p1.ipHasPmtu4 p1.ipHasPmtu6
      p1.ipWantWake p1.ipReasmEarliest p1.tcpRows p1.tcpOwedLen p1.tcpDefMask
      p1.tcpPrep p1.tcpDueAt p1.tcpInput p1.tcpPending p1.tcpCalled p1.tcpReported p1.tcpRepOwed p1.tcpRoomGiven
      p1.udpLeaving
  have hPoll2 : iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice borrowTcpSocketsMemory borrowUdpSockMem
      iface2 iface2.now ⟨[pkt], none⟩ s₆ =
      ok (.SocketStateChanged, iface3, ⟨[], none⟩, s₇) := by
    rw [poll_dispatch, p1.mediumIp]
    dsimp only
    rw [poll_medium_dispatch true bareIpLoopbackDevice borrowTcpSocketsMemory borrowUdpSockMem
      iface2 iface2 iface2 iface2.now iface2.now ⟨[pkt], none⟩ s₆
      (borrow_advance_time_same iface2) (by simp [p1.changedFalse])]
    have hGenEq : ¬ (s₆.config_gen != iface2.stack.config_gen) = true := by
      rw [p1.configGenEq]; simp
    rw [ite_eq_right hGenEq]
    apply thenOk hPrePull
    apply thenOk hRxRun
    apply thenOk hPullEmpty
    exact hFinishCycle
  exact ⟨iface3, s₇, qTxEmpty, qRx1, mRx, metRx, payRx, hPoll2,
    by rw [hUdpEq7]; exact p1.udpEntriesEq,
    by rw [hUdpEq7]; exact p1.udpSetEq,
    by rw [hUdpEq7],
    hRxView, hMRxLoc, hMRxRem, hMRxPort, hMRxEnt, hMRxOct⟩

#print axioms borrow_deliver_frame_ip_loopback
#print axioms borrowed_udp_loopback_poll2_ingress

end StackGlue.Poll
