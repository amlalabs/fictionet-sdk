import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeColdSync
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangePoll1
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeIngress

/-! # End-to-end cold builder-order borrowed `&mut [T]` bare-IP loopback UDP exchange

Composes the complete public borrowed-slice UDP loopback exchange starting from
the actual cold builder order without any staged UDP source, preceding
`Tcp.set_device_mtu`, prior poll, parsed-packet, queue-write, or receive-success
premise:

1. `InterfaceOf.new` and `InterfaceOf.configure` at standard `7172/6000`
   installing `192.0.2.1/32` over `bareIpLoopbackDevice`;
2. cold borrowed `&mut [T]` `Tcp.new` (`device_mtu = 0#u32`), `Udp.new`
   (`HostConfig.ZERO` + `udpKey`, `UdpAddresses.NONE`, `source4 = 0`,
   `source6 = 0`, `size4_max = 0`, `size6_max = 0`), and `SocketSet.new`
   (`config_gen = 0#u64`, `payload4_max = Usize.MAX`, `payload6_max = Usize.MAX`),
   for arbitrary `(id : U32)` and `(tcpKey udpKey : Std.Array U8 32#usize)`,
   instantiating `BuilderColdStart`;
3. pre-poll `add_udp` twice (`hA ≠ hB`), wildcard `bind` twice storing
   `checked4 = .Unchecked` and `checked6 = .Unchecked`, and nonempty
   `send_slice` (`0 < data.length ≤ 1452`) queuing `mPre` (`mPre.local = V4 [0; 4]`,
   `mPre.entry = .Outbound portA .Unchecked 0#u8 none .Want`) while lower-layer
   `Udp.call .Send` refuses every optionless send with `DoesNotFit`;
4. negative check (a) omitting `InterfaceOf.poll`: `recv_slice` yields
   `WouldBlock` on both handles and `¬ BorrowedUdpReceiveObserved`;
5. first actual `InterfaceOf.poll`: executes `sync_sockets_slow` before the
   first emitted frame, writing `device_mtu = 1500#u32 = iface1.cx.device_ip_mtu`,
   installing `source4 = 192.0.2.1`, `size4_max = 1480`, `size6_max = 1460`,
   `payload4_max = 1472`, `payload6_max = 1452`, promoting `.Unchecked -> .Held`
   while retaining `mSynced.local = V4 [0; 4]` (which refutes `CheckedSource`
   and resolves to `V4 192.0.2.1 ≠ mSynced.local`), and emits `pkt` into
   `bareIpLoopbackDevice` (`⟨[pkt], none⟩`) with `Ipv4Encodes` and `Udp.Encodes`;
6. second actual `InterfaceOf.poll`: receives `pkt` from `bareIpLoopbackDevice`,
   delivers the datagram into row 1's receive queue, empties the loopback queue
   to `⟨[], none⟩`, and runs idle egress;
7. negative check (b) on sender handle `hA` (`WouldBlock` and
   `¬ BorrowedUdpReceiveObserved`), positive readback on destination handle `hB`
   (exact length `data.length`, exact sent octets `buf.val.take count.val = data.val`,
   exact remote `192.0.2.1:portA`, exact local `some 192.0.2.1`,
   `BorrowedUdpReceiveObserved`), and negative check (c) post-drain second
   `recv_slice` on `hB` (`WouldBlock`).

Also provides the concrete `"Hi"` (`[0x48#u8, 0x69#u8]`, ports `5000 -> 5001`,
`192.0.2.1`) instantiation alongside the general nonempty payload theorem. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)
local notation:max "wire" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private abbrev borrowUdpMem := borrowUdpMemory .Off
private abbrev borrowUdpSockMem := borrowUdpSocketsMemory .Off
private abbrev bMetaRead := borrowUdpMem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev bMetaWrite := borrowUdpMem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev bPayRead := borrowUdpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev bPayWrite := borrowUdpMem.coreconvertAsMutSelf_PayloadSliceU8Inst

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem cold_row_of_same_table (s₁ s₂ : AppBorrowSockets) (h : sockets.UdpHandle) (idx : Usize)
    (hEnt : s₂.udp.entries = s₁.udp.entries)
    (hRow : sockets.udp.UdpSockets.row_of borrowUdpSockMem s₁.udp h = ok (.Ok idx)) :
    sockets.udp.UdpSockets.row_of borrowUdpSockMem s₂.udp h = ok (.Ok idx) := by
  unfold sockets.udp.UdpSockets.row_of at hRow ⊢
  rw [hEnt]
  exact hRow

theorem borrowed_udp_cold_poll1_egress
    {s0 iface1 : iface.InterfaceOf R0 MB0}
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {stamp : time.Instant}
    (cfg : BareIpLoopbackConfigured s0 iface1 sources ports ipv4Ids stamp)
    {id : U32} {tcpKey udpKey : Std.Array U8 32#usize}
    {tcpHost : AppBorrowTcpHost} {udpState : AppBorrowUdpState} {ss s₅ : AppBorrowSockets}
    (start : StandardBorrowedSocketStartBeforeSync id tcpKey udpKey tcpHost udpState ss)
    {qTx : Queue (Slice Meta) (Slice U8)} {mPre : Meta} {met : Slice Meta} {pay data : Slice U8}
    {portA portB : U16}
    (hTcpEq : s₅.tcp = ss.tcp)
    (hConfigGen0 : s₅.config_gen = 0#u64)
    (hUdpCount : s₅.udp.count = 2#usize)
    (hUdpState : s₅.udp.udp = { ss.udp.udp with
      rows := mkSlice
        [{ concreteEmptySocket with port := portA, checked4 := .Unchecked, checked6 := .Unchecked, tx := qTx },
         { concreteEmptySocket with port := portB, checked4 := .Unchecked, checked6 := .Unchecked }]
        (by simp) })
    (view : UdpQueue.View bMetaRead bPayRead qTx [mPre] met pay)
    (hLoc : mPre.local = .V4 (Array.repeat 4#usize 0#u8))
    (hRem : mPre.remote = .V4 borrowedBareIpLoopbackOctets) (hPort : mPre.port = portB)
    (hEnt : mPre.entry = .Outbound portA .Unchecked 0#u8 none .Want)
    (hOct : UdpQueue.octetsOf pay.val mPre = data.val)
    (hFit : data.length ≤ 1452) :
    let mSynced : Meta := { mPre with entry := .Outbound portA .Held 0#u8 none .Want }
    ∃ iface2 sSync s₆ pkt udpOut d,
      iface.InterfaceOf.sync_sockets_slow borrowTcpSocketsMemory borrowUdpSockMem iface1
        (clockedSockets s₅ iface1.stack.last_now) = ok sSync ∧
      sSync.tcp.host.device_mtu = iface1.cx.device_ip_mtu ∧
      sSync.tcp.host.device_mtu = 1500#u32 ∧
      sSync.udp.udp.source4 = bareIpLoopbackCidr.address ∧
      sSync.udp.udp.size4_max = 1480#usize ∧
      sSync.udp.udp.size6_max = 1460#usize ∧
      sSync.udp.payload4_max = 1472#usize ∧
      sSync.udp.payload6_max = 1452#usize ∧
      mSynced.local = .V4 (Array.repeat 4#usize 0#u8) ∧
      mSynced.entry = .Outbound portA .Held 0#u8 none .Want ∧
      (∀ (c : UdpLayerSim.Cfg), c.s4 = bareIpLoopbackCidr.address →
        ¬ UdpLayerSim.CheckedSource c mSynced .Held) ∧
      resolved mSynced.local sSync.udp.udp.source4 sSync.udp.udp.source6 =
        ok (.V4 borrowedBareIpLoopbackOctets) ∧
      addresses.Address.V4 borrowedBareIpLoopbackOctets ≠ mSynced.local ∧
      (∀ (now : U64) (out : Slice U8), out.length = 8 + mSynced.len.val →
        ∃ (len : Usize) (u' : AppBorrowUdpState) (wireOut : Slice U8),
          len.val = 8 + mSynced.len.val ∧
          Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare borrowUdpMem
            sSync.udp.udp now =
            ok (some
              { len := len
                least := 0#usize
                requested :=
                  { source := .V4 borrowedBareIpLoopbackOctets
                    destination := .V4 borrowedBareIpLoopbackOctets
                    protocol := PROTOCOL
                    tos := 0#u8
                    hop_limit := none
                    df_mode := .Want
                    options := ()
                    payload := UScalar.cast .U32 len
                    receiver_limit := none
                    initializing := false } },
              { sSync.udp.udp with chosen := 0#usize }) ∧
          Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit borrowUdpMem
            { sSync.udp.udp with chosen := 0#usize } now out = ok (u', wireOut) ∧
          wireOut.length = 8 + mSynced.len.val ∧
          wireOut.val.drop 8 = data.val ∧
          Udp.Encodes
            { addrs := emittedUdpIpv4Addrs borrowedBareIpLoopbackOctets borrowedBareIpLoopbackOctets }
            ⟨portA.val, portB.val, octs data.val⟩
            (octs wireOut.val)) ∧
      s₆.tcp.host.device_mtu = iface1.cx.device_ip_mtu ∧
      Poll1EgressOut iface1 iface2 s₅ s₆ pkt udpOut data portA portB d ∧
      ∃ scratch : Slice U8, scratch.length = 8 + data.length ∧
        Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit borrowUdpMem
          { sSync.udp.udp with chosen := 0#usize } iface1.stack.last_now scratch =
          ok (s₆.udp.udp, udpOut) := by
  intro mSynced
  have hMLen : mPre.len.val = data.length := by
    have hO : (UdpQueue.octetsOf pay.val mPre).length = data.val.length := congrArg List.length hOct
    rcases view.layout with ⟨u', w', hs⟩
    have hS := hs.split; simp only [List.map_nil] at hS
    have hFits := hs.fits
    cases u' with
    | nil => exact (hs.nonempty rfl).elim
    | cons r rs =>
      simp only [List.cons_append, List.cons.injEq] at hS; obtain ⟨rfl, -⟩ := hS
      have hPL : pay.val.length = pay.length := rfl
      have hDL : data.val.length = data.length := rfl
      have := UdpRing.lastEnd_ge (UdpQueue.run mPre) rs hs.contig; dsimp [UdpQueue.run] at this hFits
      simp only [UdpQueue.octetsOf, List.length_take, List.length_drop,
        Nat.min_eq_left (by omega : mPre.len.val ≤ pay.val.length - mPre.offset.val)] at hO
      omega
  have hTcpEqC : (clockedSockets s₅ iface1.stack.last_now).tcp = { ss.tcp with now := iface1.stack.last_now } := by
    change { s₅.tcp with now := iface1.stack.last_now } = _
    rw [hTcpEq]
  obtain ⟨qTx', met', sSync, hSyncRun, hSyncGen, _, _, hSyncTcp, hSyncMtu1500, hSyncMtuEq,
    hSyncSet, hSyncEnt, hSyncCnt, hSyncPay4, hSyncPay6, hSyncUdp, hView',
    hMSyncLoc, hMSyncRem, hMSyncPort, hMSyncEnt, hOct'⟩ :=
    borrow_cold_sync_sockets_slow (s₅ := clockedSockets s₅ iface1.stack.last_now) cfg
      (by rw [clockedSockets_udp, hUdpState]) (by rw [clockedSockets_config_gen, hConfigGen0])
      (by rw [clockedSockets_udp, hUdpState]; exact start.udpDeferredAt)
      (by rw [hTcpEqC]; exact start.tcpDeferredMask)
      view hLoc hRem hEnt
  rw [clockedSockets_udp] at hSyncSet hSyncEnt hSyncCnt hSyncUdp
  have hPlaceholder := borrow_cold_synced_placeholder_correspondence
    (u := sSync.udp.udp) (portB := portB)
    (by rw [hSyncUdp])
    (by rw [hSyncUdp, hUdpState]; exact start.udpTurn)
    (by rw [hSyncUdp])
    (by rw [hSyncUdp])
    (by rw [hSyncUdp, hUdpState]; exact start.udpSendErr)
    (by rw [hSyncUdp, hUdpState]; exact start.udpDeferredAt)
    hView' hMSyncLoc hMSyncRem hMSyncEnt (by change mPre.len.val ≤ 1452; omega)
  have hPrepEmit : ∀ (now : U64) (out : Slice U8), out.length = 8 + mSynced.len.val →
      ∃ (len : Usize) (u' : AppBorrowUdpState) (wireOut : Slice U8),
        len.val = 8 + mSynced.len.val ∧
        Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare borrowUdpMem
          sSync.udp.udp now =
          ok (some
            { len := len
              least := 0#usize
              requested :=
                { source := .V4 borrowedBareIpLoopbackOctets
                  destination := .V4 borrowedBareIpLoopbackOctets
                  protocol := PROTOCOL
                  tos := 0#u8
                  hop_limit := none
                  df_mode := .Want
                  options := ()
                  payload := UScalar.cast .U32 len
                  receiver_limit := none
                  initializing := false } },
            { sSync.udp.udp with chosen := 0#usize }) ∧
        Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit borrowUdpMem
          { sSync.udp.udp with chosen := 0#usize } now out = ok (u', wireOut) ∧
        wireOut.length = 8 + mSynced.len.val ∧
        wireOut.val.drop 8 = data.val ∧
        Udp.Encodes
          { addrs := emittedUdpIpv4Addrs borrowedBareIpLoopbackOctets borrowedBareIpLoopbackOctets }
          ⟨portA.val, portB.val, octs data.val⟩
          (octs wireOut.val) := by
    intro now out hOutRoom
    obtain ⟨len, u', wireOut, hLen, hPrep, hEmit, hWLen, hWDrop, hWEnc⟩ :=
      hPlaceholder.2.2.2 now out hOutRoom
    rw [hOct', hOct] at hWDrop hWEnc
    rw [hMSyncPort, hPort] at hWEnc
    exact ⟨len, u', wireOut, hLen, hPrep, hEmit, hWLen, hWDrop, hWEnc⟩
  have hTxPos : 0 < qTx'.len.val := by rw [hView'.len]; simp
  let sPull : AppBorrowSockets := { sSync with udp_quiet := false }
  have hRxEmpty : iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice
      borrowTcpSocketsMemory borrowUdpSockMem iface1 iface1.now ⟨[], none⟩ sPull =
      ok (false, iface1, ⟨[], none⟩, sPull) :=
    (receive_frames_loop_iff true false bareIpLoopbackDevice borrowTcpSocketsMemory borrowUdpSockMem
      iface1.now iface1 ⟨[], none⟩ sPull false _).mpr (.stop rfl)
  have hPullRun : iface.InterfaceOf.pull_phase borrowTcpSocketsMemory borrowUdpSockMem iface1 sSync =
      ok (false, iface1, sPull) := by
    apply borrow_pull_phase_queued cfg.linkOwedUpLen cfg.stackLinkDue cfg.lastNowLeMax
      cfg.generationEq
      (by rw [hSyncTcp, hTcpEqC]; exact start.tcpReportsOwed)
      (by rw [hSyncCnt]; exact hUdpCount) (by rw [hSyncUdp])
      (by rw [hSyncUdp, hUdpState]; exact start.udpTurn)
      (by rw [hSyncUdp, hUdpState]; exact start.udpSendErr)
      (by rw [hSyncUdp, hUdpState]; exact start.udpDeferredAt)
      (by rw [hSyncUdp, hUdpState]; exact start.udpBootstrap)
      (by rw [hSyncUdp]) (by rw [hSyncUdp]) hTxPos
      (UdpQueue.front_view bMetaRead bMetaWrite bPayRead bPayWrite hView')
      hMSyncRem hMSyncEnt (by change mPre.len.val ≤ 1452; omega)
  have hPullRun2 : iface.InterfaceOf.pull_phase borrowTcpSocketsMemory borrowUdpSockMem iface1 sPull =
      ok (false, iface1, sPull) := by
    apply borrow_pull_phase_queued cfg.linkOwedUpLen cfg.stackLinkDue cfg.lastNowLeMax
      cfg.generationEq
      (by rw [hSyncTcp, hTcpEqC]; exact start.tcpReportsOwed)
      (by rw [hSyncCnt]; exact hUdpCount) (by rw [hSyncUdp])
      (by rw [hSyncUdp, hUdpState]; exact start.udpTurn)
      (by rw [hSyncUdp, hUdpState]; exact start.udpSendErr)
      (by rw [hSyncUdp, hUdpState]; exact start.udpDeferredAt)
      (by rw [hSyncUdp, hUdpState]; exact start.udpBootstrap)
      (by rw [hSyncUdp]) (by rw [hSyncUdp]) hTxPos
      (UdpQueue.front_view bMetaRead bMetaWrite bPayRead bPayWrite hView')
      hMSyncRem hMSyncEnt (by change mPre.len.val ≤ 1452; omega)
  obtain ⟨link', hostNow, s₆, qTxEmpty, pkt, udpOut, d, hLinkShape, hFinishCycle,
    hGen6, hTcpHost6, hDue6, hIn6, hPend6, hCall6, hRep6, hRg6, hEnt6, hCnt6, hSet6,
    hSE6, hDef6, hTurn6, hQEmptyLen, hRows6,
    hPktLen, hUdpOutLen, hDrop20, hIpEnc, hIhl, hTot, hDf, hMf, hFrag, hTtl, hProto,
    hSrc, hDst, hOpts, hPay, hUdpEnc, hNativeEmit⟩ :=
    borrow_poll1_finish_cycle iface1 sPull qTx' mSynced met' pay data portA portB
      cfg.linkOwedLen cfg.stackLinkDue cfg.lastNowLeMax cfg.turnEq cfg.ipV4Len cfg.ipV4Head
      (by rw [cfg.ipConfig]; rfl) cfg.ipLast4 cfg.ipRedirect4 cfg.ipRoutes4Len cfg.ipRoutes6Len
      cfg.ipIcmpLen cfg.ipHasPmtu4 cfg.ipHasPmtu6 cfg.ipPayloadMax4 cfg.ipWantWake
      cfg.ipReasmEarliest
      (by change sSync.tcp.host.rows = _; rw [hSyncTcp, hTcpEqC]; exact start.tcpRows)
      (by change sSync.tcp.host.owed_len = _; rw [hSyncTcp, hTcpEqC]; exact start.tcpOwedLen)
      (by change sSync.tcp.host.deferred_mask = _; rw [hSyncTcp, hTcpEqC]; exact start.tcpDeferredMask)
      (by change sSync.tcp.host.prepared = _; rw [hSyncTcp, hTcpEqC]; exact start.tcpPrepared)
      (by change sSync.tcp.due_at = _; rw [hSyncTcp])
      (by change sSync.tcp.input = _; rw [hSyncTcp])
      (by change sSync.tcp.pending = _; rw [hSyncTcp, hTcpEqC]; exact start.tcpPending)
      (by change sSync.tcp.called = _; rw [hSyncTcp, hTcpEqC]; exact start.tcpCalled)
      (by change sSync.tcp.reported = _; rw [hSyncTcp, hTcpEqC]; exact start.tcpReported)
      (by change sSync.udp.count = _; rw [hSyncCnt]; exact hUdpCount)
      (by change sSync.udp.udp.rows = _; rw [hSyncUdp])
      (by change sSync.udp.udp.turn = _; rw [hSyncUdp, hUdpState]; exact start.udpTurn)
      (by change sSync.udp.udp.source4 = _; rw [hSyncUdp])
      (by change sSync.udp.udp.size4_max = _; rw [hSyncUdp])
      (by change sSync.udp.udp.size6_max = _; rw [hSyncUdp])
      (by change sSync.udp.udp.send_error = _; rw [hSyncUdp, hUdpState]; exact start.udpSendErr)
      (by change sSync.udp.udp.deferred_at = _; rw [hSyncUdp, hUdpState]; exact start.udpDeferredAt)
      (by change sSync.udp.udp.bootstrap = _; rw [hSyncUdp, hUdpState]; exact start.udpBootstrap)
      hView' hMSyncLoc hMSyncRem (hMSyncPort.trans hPort) hMSyncEnt (hOct'.trans hOct) hMLen hFit
  let st2 : Stack R0 MB0 :=
    { iface1.stack with
      link := link',
      ip := { iface1.stack.ip with host := { iface1.stack.ip.host with
        now := hostNow, last4 := (bareIpLoopbackCidr.address, some bareIpLoopbackCidr.address),
        last4_until := core.num.U64.MAX } },
      turn := .First }
  let iface2 : iface.InterfaceOf R0 MB0 := { iface1 with stack := st2 }
  have hPoll1 : iface.InterfaceOf.poll bareIpLoopbackDevice borrowTcpSocketsMemory borrowUdpSockMem
      iface1 iface1.now ⟨[], none⟩ s₅ = ok (.SocketStateChanged, iface2, ⟨[pkt], none⟩, s₆) := by
    rw [poll_dispatch, cfg.mediumIp]
    rw [poll_medium_dispatch true bareIpLoopbackDevice borrowTcpSocketsMemory borrowUdpSockMem
      iface1 iface1 iface1 iface1.now iface1.now ⟨[], none⟩ s₅
      (borrow_advance_time_same iface1) (by simp [cfg.changedFalse])]
    have hGenNe : (s₅.config_gen != iface1.stack.config_gen) = true := by
      rw [hConfigGen0]; simp [bne_iff_ne, Ne.symm cfg.configGenNz]
    rw [ite_eq_left hGenNe]
    apply thenOk (by rw [hConfigGen0]; exact borrowed_has_aux_flag_zero)
    rw [ite_eq_right (by decide)]
    apply thenOk hSyncRun
    apply thenOk hPullRun
    apply thenOk hRxEmpty
    apply thenOk hPullRun2
    exact hFinishCycle
  have hLinkMed : link'.medium = .Ip := by rcases hLinkShape with rfl | ⟨_, rfl⟩ <;> exact cfg.mediumIp
  have hLinkRL : link'.receive_limit = core.num.Usize.MAX := by
    rcases hLinkShape with rfl | ⟨_, rfl⟩ <;> exact cfg.receiveLimit
  have hLinkOL : link'.owed_len = 0#usize := by
    rcases hLinkShape with rfl | ⟨_, rfl⟩ <;> exact cfg.linkOwedLen
  have hLinkOUL : link'.owed_up_len = 0#usize := by
    rcases hLinkShape with rfl | ⟨_, rfl⟩ <;> exact cfg.linkOwedUpLen
  have hLinkDue : link'.due = core.num.U64.MAX := by
    rcases hLinkShape with rfl | ⟨_, rfl⟩ <;> exact cfg.linkDue
  have hLinkArpDue : link'.arp_due = core.num.U64.MAX := by
    rcases hLinkShape with rfl | ⟨_, rfl⟩ <;> exact cfg.linkArpDue
  have hMtu6 : s₆.tcp.host.device_mtu = iface1.cx.device_ip_mtu := by
    rw [hTcpHost6]; exact hSyncMtuEq
  refine ⟨iface2, sSync, s₆, pkt, udpOut, d,
    hSyncRun, hSyncMtuEq, hSyncMtu1500,
    by rw [hSyncUdp], by rw [hSyncUdp], by rw [hSyncUdp], hSyncPay4, hSyncPay6,
    hMSyncLoc, hMSyncEnt, hPlaceholder.1, hPlaceholder.2.1, hPlaceholder.2.2.1, hPrepEmit, hMtu6,
    ⟨hPoll1, rfl, cfg.changedFalse, hLinkMed, hLinkRL, hLinkOL, hLinkOUL, hLinkDue, hLinkArpDue,
      cfg.stackLinkDue, rfl, cfg.lastNowLeMax,
      hGen6.trans hSyncGen, cfg.generationEq, rfl, cfg.ipConfig, cfg.ipV4Len, cfg.ipV4Head, cfg.ipV6Len,
      cfg.ipIcmpLen, cfg.ipRoutes4Len, cfg.ipRoutes6Len, cfg.ipHasPmtu4, cfg.ipHasPmtu6,
      cfg.ipWantWake, cfg.ipGroups4Len, cfg.ipAcquiring4, cfg.ipReasmEarliest,
      by rw [hTcpHost6]; change sSync.tcp.host.rows = _; rw [hSyncTcp, hTcpEqC]; exact start.tcpRows,
      by rw [hTcpHost6]; change sSync.tcp.host.owed_len = _; rw [hSyncTcp, hTcpEqC]; exact start.tcpOwedLen,
      by rw [hTcpHost6]; change sSync.tcp.host.deferred_mask = _; rw [hSyncTcp, hTcpEqC]; exact start.tcpDeferredMask,
      by rw [hTcpHost6]; change sSync.tcp.host.prepared = _; rw [hSyncTcp, hTcpEqC]; exact start.tcpPrepared,
      by rw [hTcpHost6]; change sSync.tcp.host.reports_owed = _; rw [hSyncTcp, hTcpEqC]; exact start.tcpReportsOwed,
      hDue6, hIn6, hPend6, hCall6, hRep6, hRg6,
      hEnt6.trans hSyncEnt, hCnt6.trans hSyncCnt, hSet6.trans hSyncSet,
      hSE6, hDef6, hTurn6, ⟨qTxEmpty, hQEmptyLen, hRows6⟩,
      hPktLen, hUdpOutLen, hDrop20, hIpEnc, hIhl, hTot, hDf, hMf, hFrag, hTtl, hProto, hSrc, hDst,
      hOpts, hPay, hUdpEnc⟩, hNativeEmit⟩

/-- Complete end-to-end cold builder-order borrowed `&mut [T]` bare-IP loopback
UDP exchange for arbitrary `(id, tcpKey, udpKey)`, any nonempty payload
(`0 < data.length ≤ 1452`, `data.length ≤ out.length`), and distinct nonzero
ports (`portA ≠ portB`), with zero staged UDP source, zero preceding
`Tcp.set_device_mtu`, and zero poll-success or receive-success premises. -/
theorem standard_borrowed_cold_udp_bare_ip_loopback_exchange
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (stamp : time.Instant) (id : U32) (tcpKey udpKey : Std.Array U8 32#usize)
    (portA portB : U16)
    (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16) (distinctPorts : portA ≠ portB)
    (data out : Slice U8) (nonempty : 0 < data.length)
    (fits : data.length ≤ 1452) (outFits : data.length ≤ out.length) :
    ∃ (iface0 iface1 iface2 iface3 : iface.InterfaceOf R0 MB0)
      (tcpHost : AppBorrowTcpHost) (udpState : AppBorrowUdpState)
      (ss s₁ s₂ s₃ s₄ s₅ sSync s₆ s₇ s₈ : AppBorrowSockets)
      (hA hB : sockets.UdpHandle) (mPre mSynced : Meta)
      (pkt udpOut buf : Slice U8) (count : Usize)
      (d : FictionetSpec.Ip.Ipv4Datagram),
      -- Actual `InterfaceOf.new` and `InterfaceOf.configure` at `7172/6000` (`192.0.2.1/32`).
      iface.InterfaceOf.new R0 MB0 bareIpLoopbackDevice none sources ports ipv4Ids
        ⟨[], none⟩ stamp = ok (some iface0, ⟨[], none⟩) ∧
      iface.InterfaceOf.set_ip_addrs iface0 bareIpLoopbackCidrs = ok (true, iface1) ∧
      -- Actual cold borrowed `&mut [T]` construction (`device_mtu = 0`, `HostConfig.ZERO`, `NONE`).
      StandardBorrowedSocketStartBeforeSync id tcpKey udpKey tcpHost udpState ss ∧
      BuilderColdStart bareIpLoopbackDevice borrowTcpSocketsMemory borrowUdpSockMem
        none sources ports ipv4Ids ⟨[], none⟩ ⟨[], none⟩ stamp id concreteTcpCfg concreteTcpArenas
        tcpKey none tcpHost tcpHost (Slice.new _) concreteUdpCfg (coldBorrowedUdpHost udpKey)
        coldBorrowedUdpArenas udpState concreteUdpEntries concreteCapacities iface0 ss ∧
      ss.tcp.host.device_mtu = 0#u32 ∧
      ss.udp.udp.source4 = 0#u32 ∧ ss.udp.udp.source6 = 0#u128 ∧
      ss.udp.udp.size4_max = 0#usize ∧ ss.udp.udp.size6_max = 0#usize ∧
      ss.udp.udp.addresses = fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE ∧
      ss.udp.payload4_max = core.num.Usize.MAX ∧ ss.udp.payload6_max = core.num.Usize.MAX ∧
      ss.config_gen = 0#u64 ∧
      -- Pre-poll `add_udp` × 2, wildcard `bind` × 2 (`.Unchecked`), lower `Udp.call .Send` refusal,
      -- and live socket-layer `send_slice`.
      sockets.SocketSet.add_udp borrowTcpSocketsMemory borrowUdpSockMem ss = ok (.Ok hA, s₁) ∧
      sockets.SocketSet.add_udp borrowTcpSocketsMemory borrowUdpSockMem s₁ = ok (.Ok hB, s₂) ∧
      hA ≠ hB ∧
      borrowedUdpBind s₂ hA portA = ok (.Ok (), s₃) ∧
      borrowedUdpBind s₃ hB portB = ok (.Ok (), s₄) ∧
      (∀ (now : U64) (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8))
          (sendOut : Slice U8), req.options.val = [] →
        Udp.call (borrowUdpMemory .Off) s₄.udp.udp now (.Send req) sendOut =
          ok (some (.Sent (.Refused .DoesNotFit)), s₄.udp.udp, sendOut)) ∧
      (∀ (RS MS : Std.Usize) (st : fictionet_stack.Stack RS MS), st.sources.1 ≠ 0#u32 →
        borrowedUdpSend s₄ st hA data ⟨⟨.V4 borrowedBareIpLoopbackOctets, portB⟩, some (.V4 (Array.repeat 4#usize 0#u8))⟩ =
        ok (.Ok (), s₅)) ∧
      mPre.local = .V4 (Array.repeat 4#usize 0#u8) ∧
      mPre.entry = .Outbound portA .Unchecked 0#u8 none .Want ∧
      -- Negative check (a): omitting `InterfaceOf.poll` yields `WouldBlock` on both handles.
      borrowedUdpRecv s₅ hA out = ok (.Err .WouldBlock, s₅, out) ∧
      borrowedUdpRecv s₅ hB out = ok (.Err .WouldBlock, s₅, out) ∧
      (∀ dest, ¬ BorrowedUdpReceiveObserved s₅ hA out dest data.val) ∧
      (∀ dest, ¬ BorrowedUdpReceiveObserved s₅ hB out dest data.val) ∧
      -- Actual `sync_sockets_slow` inside Poll 1 before the first emitted frame + placeholder check.
      iface.InterfaceOf.sync_sockets_slow borrowTcpSocketsMemory borrowUdpSockMem iface1
        (clockedSockets s₅ iface1.stack.last_now) =
        ok sSync ∧
      sSync.tcp.host.device_mtu = iface1.cx.device_ip_mtu ∧
      sSync.tcp.host.device_mtu = 1500#u32 ∧
      sSync.udp.udp.source4 = bareIpLoopbackCidr.address ∧
      sSync.udp.udp.size4_max = 1480#usize ∧ sSync.udp.udp.size6_max = 1460#usize ∧
      sSync.udp.payload4_max = 1472#usize ∧ sSync.udp.payload6_max = 1452#usize ∧
      mSynced.local = .V4 (Array.repeat 4#usize 0#u8) ∧
      mSynced.entry = .Outbound portA .Held 0#u8 none .Want ∧
      (∀ (c : UdpLayerSim.Cfg), c.s4 = bareIpLoopbackCidr.address →
        ¬ UdpLayerSim.CheckedSource c mSynced .Held) ∧
      resolved mSynced.local sSync.udp.udp.source4 sSync.udp.udp.source6 =
        ok (.V4 borrowedBareIpLoopbackOctets) ∧
      addresses.Address.V4 borrowedBareIpLoopbackOctets ≠ mSynced.local ∧
      -- Poll 1: actual `InterfaceOf.poll` syncs and emits `pkt` to `bareIpLoopbackDevice`.
      iface.InterfaceOf.poll bareIpLoopbackDevice borrowTcpSocketsMemory borrowUdpSockMem
        iface1 iface1.now ⟨[], none⟩ s₅ = ok (.SocketStateChanged, iface2, ⟨[pkt], none⟩, s₆) ∧
      s₆.tcp.host.device_mtu = iface1.cx.device_ip_mtu ∧
      FictionetSpec.Ip.Ipv4Encodes d (wire pkt.val) ∧
      d.header.src.toNat = bareIpLoopbackCidr.address.val ∧
      d.header.dst.toNat = bareIpLoopbackCidr.address.val ∧
      d.header.protocol.toNat = 17 ∧
      d.payload = wire udpOut.val ∧
      (wire pkt.val).drop 20 = wire udpOut.val ∧
      udpOut.val.drop 8 = data.val ∧
      Udp.Encodes
        { addrs := .v4 (wire borrowedBareIpLoopbackOctets.val)
            (wire borrowedBareIpLoopbackOctets.val) (by decide) (by decide) }
        ⟨portA.val, portB.val, wire data.val⟩ (wire udpOut.val) ∧
      -- Poll 2: actual `InterfaceOf.poll` receives `pkt` from `bareIpLoopbackDevice` into row 1.
      iface.InterfaceOf.poll bareIpLoopbackDevice borrowTcpSocketsMemory borrowUdpSockMem
        iface2 iface2.now ⟨[pkt], none⟩ s₆ = ok (.SocketStateChanged, iface3, ⟨[], none⟩, s₇) ∧
      -- Negative check (b): after Poll 2, sender handle `hA` yields `WouldBlock`.
      borrowedUdpRecv s₇ hA out = ok (.Err .WouldBlock, s₇, out) ∧
      (∀ dest, ¬ BorrowedUdpReceiveObserved s₇ hA out dest data.val) ∧
      -- Positive readback on destination handle `hB`: exact octets, length, and endpoints.
      borrowedUdpRecv s₇ hB out =
        ok (.Ok (count, ⟨⟨.V4 borrowedBareIpLoopbackOctets, portA⟩,
          some (.V4 borrowedBareIpLoopbackOctets)⟩), s₈, buf) ∧
      count.val = data.length ∧
      buf.val.take count.val = data.val ∧
      BorrowedUdpReceiveObserved s₇ hB out
        ⟨⟨.V4 borrowedBareIpLoopbackOctets, portA⟩, some (.V4 borrowedBareIpLoopbackOctets)⟩
        data.val ∧
      -- Negative check (c): post-drain second `recv_slice` on `hB` yields `WouldBlock`.
      borrowedUdpRecv s₈ hB out = ok (.Err .WouldBlock, s₈, out) := by
  obtain ⟨iface0, iface1, cfg⟩ := bare_ip_loopback_configured sources ports ipv4Ids stamp
  obtain ⟨tcpHost, udpState, ss, start⟩ := standard_borrowed_socket_start_before_sync id tcpKey udpKey
  have hCold := (start.toBuilderColdStart cfg.ifaceNew).1
  have hRemoteValid : core.num.U32.from_be_bytes borrowedBareIpLoopbackOctets ≠ 0#u32 := by
    rw [borrowedBareIpLoopbackOctets_from_be_bytes]; decide
  obtain ⟨hA, hB, s₁, s₂, s₃, s₄, s₅, qTx, mPre, met, pay,
    hAdd1, hAdd2, hBind1, hBind2, hSend, hColdCallSend,
    _, _, _, _, hNe, hTcp5, hGen0, _, _, hUdpCnt5, _, _, _, hUdp5,
    hView5, hLoc5, hRem5, hPort5, hEnt5, hOct5,
    hRowA5, hRowB5, hRecvA5, hRecvB5, hNoObsA5, hNoObsB5, _⟩ :=
    standard_borrowed_cold_udp_pair_send_without_poll start portA portB nonzeroA nonzeroB distinctPorts
      borrowedBareIpLoopbackOctets hRemoteValid data out nonempty fits
  obtain ⟨iface2, sSync, s₆, pkt, udpOut, d,
    hSyncRun, hSyncMtuEq, hSyncMtu1500, hSyncSrc4, hSyncS4, hSyncS6, hSyncPay4, hSyncPay6,
    hMSyncLoc, hMSyncEnt, hRefutes, hResolved, hNeLocal, _, hMtu6, p1, _⟩ :=
    borrowed_udp_cold_poll1_egress cfg start hTcp5 hGen0 hUdpCnt5 hUdp5
      hView5 hLoc5 hRem5 hPort5 hEnt5 hOct5 fits
  have hUdpDrop8 : udpOut.val.drop 8 = data.val := by
    obtain ⟨_, _, _, x, hEq, _⟩ := p1.udpEnc
    apply UdpLayerRfc.octs_inj
    rw [List.map_drop]
    change (wire udpOut.val).drop 8 = wire data.val
    rw [hEq, Udp.layout_eq]
    change List.drop Udp.headerLen _ = _
    exact List.drop_left' (Udp.length_headerBytes _)
  obtain ⟨iface3, s₇, qTxEmpty, qRx1, mRx, metRx, payRx,
    hPoll2, hEnt7, _, hRows7, hRxView, hMRxLoc, hMRxRem, hMRxPort, hMRxEnt, hMRxOct⟩ :=
    borrowed_udp_loopback_poll2_ingress p1 distinctPorts nonzeroB fits
  have hRowA7 : sockets.udp.UdpSockets.row_of borrowUdpSockMem s₇.udp hA = ok (.Ok 0#usize) :=
    cold_row_of_same_table s₅ s₇ hA 0#usize hEnt7 hRowA5
  have hRowB7 : sockets.udp.UdpSockets.row_of borrowUdpSockMem s₇.udp hB = ok (.Ok 1#usize) :=
    cold_row_of_same_table s₅ s₇ hB 1#usize hEnt7 hRowB5
  have hReadA7 : s₇.udp.udp.rows.val[(0#usize : Usize).val]? =
      some { concreteEmptySocket with port := portA, checked4 := .Held, tx := qTxEmpty } := by
    rw [hRows7]; simp [mkSlice_val]
  have hReadB7 : s₇.udp.udp.rows.val[(1#usize : Usize).val]? =
      some { concreteEmptySocket with port := portB, checked4 := .Held, rx := qRx1 } := by
    rw [hRows7]; simp [mkSlice_val]
  have hRecvA7 : borrowedUdpRecv s₇ hA out = ok (.Err .WouldBlock, s₇, out) :=
    borrowed_udp_recv_empty s₇ hA 0#usize _ out hRowA7 hReadA7 rfl
  have hNoObsA7 : ∀ dest, ¬ BorrowedUdpReceiveObserved s₇ hA out dest data.val :=
    fun dest => borrowed_udp_empty_no_observation s₇ hA 0#usize _ out dest data.val
      hRowA7 hReadA7 rfl
  have hDataNeNil : UdpQueue.octetsOf payRx.val mRx ≠ [] := by
    rw [hMRxOct]; intro hNil
    have : data.length = 0 := by simpa [Slice.length] using congrArg List.length hNil
    omega
  obtain ⟨count, s₈, buf, hRecvB7, hCountEq, hPrefix, hObsB7, hRecvB8⟩ :=
    borrowed_udp_recv_observed_and_drained s₇ hB 1#usize _ mRx metRx payRx out
      hRowB7 hReadB7 hRxView hMRxEnt hDataNeNil (by rw [hMRxOct]; exact outFits)
  rw [hMRxRem, hMRxPort, hMRxLoc] at hRecvB7 hObsB7
  rw [hMRxOct] at hCountEq hPrefix hObsB7
  exact ⟨iface0, iface1, iface2, iface3, tcpHost, udpState,
    ss, s₁, s₂, s₃, s₄, s₅, sSync, s₆, s₇, s₈,
    hA, hB, mPre, { mPre with entry := .Outbound portA .Held 0#u8 none .Want },
    pkt, udpOut, buf, count, d,
    cfg.ifaceNew, cfg.ifaceSetIpAddrs, start, hCold,
    start.tcpMtu, start.udpSource4, start.udpSource6, start.udpSize4Max, start.udpSize6Max,
    start.udpAddresses, start.udpPay4Max, start.udpPay6Max, start.configGen,
    hAdd1, hAdd2, hNe, hBind1, hBind2, hColdCallSend, hSend, hLoc5, hEnt5,
    hRecvA5, hRecvB5, hNoObsA5, hNoObsB5,
    hSyncRun, hSyncMtuEq, hSyncMtu1500, hSyncSrc4, hSyncS4, hSyncS6, hSyncPay4, hSyncPay6,
    hMSyncLoc, hMSyncEnt, hRefutes, hResolved, hNeLocal,
    p1.poll1, hMtu6, p1.ipEnc, p1.ipSrc, p1.ipDst, p1.ipProto, p1.ipPay, p1.pktDrop20,
    hUdpDrop8, p1.udpEnc,
    hPoll2, hRecvA7, hNoObsA7, hRecvB7, hCountEq, hPrefix, hObsB7, hRecvB8⟩

/-- Concrete `"Hi"` (`[0x48#u8, 0x69#u8]`) instantiation of the cold
builder-order borrowed `&mut [T]` bare-IP loopback UDP exchange
(`192.0.2.1:5000 -> 192.0.2.1:5001`) for arbitrary `(id, tcpKey, udpKey)`. -/
theorem concrete_borrowed_cold_udp_bare_ip_loopback_exchange_hi
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (stamp : time.Instant) (id : U32) (tcpKey udpKey : Std.Array U8 32#usize) :
    let payload : Slice U8 := mkSlice [0x48#u8, 0x69#u8] (by simp)
    let outBuf : Slice U8 := mkSlice [0#u8, 0#u8, 0#u8, 0#u8] (by simp)
    ∃ (iface0 iface1 iface2 iface3 : iface.InterfaceOf R0 MB0)
      (tcpHost : AppBorrowTcpHost) (udpState : AppBorrowUdpState)
      (ss s₁ s₂ s₃ s₄ s₅ sSync s₆ s₇ s₈ : AppBorrowSockets)
      (hA hB : sockets.UdpHandle) (mPre mSynced : Meta)
      (pkt udpOut buf : Slice U8) (count : Usize)
      (d : FictionetSpec.Ip.Ipv4Datagram),
      iface.InterfaceOf.new R0 MB0 bareIpLoopbackDevice none sources ports ipv4Ids
        ⟨[], none⟩ stamp = ok (some iface0, ⟨[], none⟩) ∧
      iface.InterfaceOf.set_ip_addrs iface0 bareIpLoopbackCidrs = ok (true, iface1) ∧
      StandardBorrowedSocketStartBeforeSync id tcpKey udpKey tcpHost udpState ss ∧
      ss.tcp.host.device_mtu = 0#u32 ∧
      ss.udp.udp.source4 = 0#u32 ∧ ss.udp.udp.source6 = 0#u128 ∧
      ss.udp.payload4_max = core.num.Usize.MAX ∧ ss.udp.payload6_max = core.num.Usize.MAX ∧
      ss.config_gen = 0#u64 ∧
      sockets.SocketSet.add_udp borrowTcpSocketsMemory borrowUdpSockMem ss = ok (.Ok hA, s₁) ∧
      sockets.SocketSet.add_udp borrowTcpSocketsMemory borrowUdpSockMem s₁ = ok (.Ok hB, s₂) ∧
      hA ≠ hB ∧
      borrowedUdpBind s₂ hA 5000#u16 = ok (.Ok (), s₃) ∧
      borrowedUdpBind s₃ hB 5001#u16 = ok (.Ok (), s₄) ∧
      (∀ (now : U64) (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8))
          (sendOut : Slice U8), req.options.val = [] →
        Udp.call (borrowUdpMemory .Off) s₄.udp.udp now (.Send req) sendOut =
          ok (some (.Sent (.Refused .DoesNotFit)), s₄.udp.udp, sendOut)) ∧
      (∀ (RS MS : Std.Usize) (st : fictionet_stack.Stack RS MS), st.sources.1 ≠ 0#u32 →
        borrowedUdpSend s₄ st hA payload ⟨⟨.V4 borrowedBareIpLoopbackOctets, 5001#u16⟩, some (.V4 (Array.repeat 4#usize 0#u8))⟩ =
        ok (.Ok (), s₅)) ∧
      mPre.local = .V4 (Array.repeat 4#usize 0#u8) ∧
      mPre.entry = .Outbound 5000#u16 .Unchecked 0#u8 none .Want ∧
      borrowedUdpRecv s₅ hA outBuf = ok (.Err .WouldBlock, s₅, outBuf) ∧
      borrowedUdpRecv s₅ hB outBuf = ok (.Err .WouldBlock, s₅, outBuf) ∧
      iface.InterfaceOf.sync_sockets_slow borrowTcpSocketsMemory borrowUdpSockMem iface1
        (clockedSockets s₅ iface1.stack.last_now) =
        ok sSync ∧
      sSync.tcp.host.device_mtu = iface1.cx.device_ip_mtu ∧
      mSynced.local = .V4 (Array.repeat 4#usize 0#u8) ∧
      mSynced.entry = .Outbound 5000#u16 .Held 0#u8 none .Want ∧
      iface.InterfaceOf.poll bareIpLoopbackDevice borrowTcpSocketsMemory borrowUdpSockMem
        iface1 iface1.now ⟨[], none⟩ s₅ = ok (.SocketStateChanged, iface2, ⟨[pkt], none⟩, s₆) ∧
      s₆.tcp.host.device_mtu = iface1.cx.device_ip_mtu ∧
      iface.InterfaceOf.poll bareIpLoopbackDevice borrowTcpSocketsMemory borrowUdpSockMem
        iface2 iface2.now ⟨[pkt], none⟩ s₆ = ok (.SocketStateChanged, iface3, ⟨[], none⟩, s₇) ∧
      borrowedUdpRecv s₇ hA outBuf = ok (.Err .WouldBlock, s₇, outBuf) ∧
      borrowedUdpRecv s₇ hB outBuf =
        ok (.Ok (count, ⟨⟨.V4 borrowedBareIpLoopbackOctets, 5000#u16⟩,
          some (.V4 borrowedBareIpLoopbackOctets)⟩), s₈, buf) ∧
      count.val = 2 ∧
      buf.val.take 2 = [0x48#u8, 0x69#u8] ∧
      borrowedUdpRecv s₈ hB outBuf = ok (.Err .WouldBlock, s₈, outBuf) ∧
      FictionetSpec.Ip.Ipv4Encodes d (wire pkt.val) ∧
      d.payload = wire udpOut.val ∧
      (wire pkt.val).drop 20 = wire udpOut.val ∧
      udpOut.val.drop 8 = [0x48#u8, 0x69#u8] ∧
      Udp.Encodes
        { addrs := .v4 (wire borrowedBareIpLoopbackOctets.val)
            (wire borrowedBareIpLoopbackOctets.val) (by decide) (by decide) }
        ⟨5000, 5001, wire [0x48#u8, 0x69#u8]⟩ (wire udpOut.val) := by
  intro payload outBuf
  have hLenP : payload.length = 2 := by simp [payload, Slice.length, mkSlice_val]
  have hLenO : outBuf.length = 4 := by simp [outBuf, Slice.length, mkSlice_val]
  obtain ⟨iface0, iface1, iface2, iface3, tcpHost, udpState,
    ss, s₁, s₂, s₃, s₄, s₅, sSync, s₆, s₇, s₈,
    hA, hB, mPre, mSynced, pkt, udpOut, buf, count, d,
    hNew, hCfg, hStart, _, hMtu0, hSrc40, hSrc60, _, _, _, hPay4Max, hPay6Max, hGen0,
    hAdd1, hAdd2, hNe, hBind1, hBind2, hColdCallSend, hSend, hPreLoc, hPreEnt,
    hRecvA5, hRecvB5, _, _,
    hSyncRun, hSyncMtu, _, _, _, _, _, _, hSyncLoc, hSyncEnt, _, _, _,
    hPoll1, hMtu6, hIpEnc, _, _, _, hIpPay, hDrop20, hDrop8, hUdpEnc,
    hPoll2, hRecvA7, _, hRecvB7, hCountEq, hPrefix, _, hRecvB8⟩ :=
    standard_borrowed_cold_udp_bare_ip_loopback_exchange sources ports ipv4Ids stamp id tcpKey udpKey
      5000#u16 5001#u16 (by decide) (by decide) (by decide) payload outBuf
      (by omega) (by omega) (by omega)
  have hCnt2 : count.val = 2 := by rw [hCountEq, hLenP]
  have hPref2 : buf.val.take 2 = [0x48#u8, 0x69#u8] := by
    rw [← hCnt2, hPrefix]; simp [payload, mkSlice_val]
  have hDrop8Hi : udpOut.val.drop 8 = [0x48#u8, 0x69#u8] := by
    simpa [payload, mkSlice_val] using hDrop8
  have hUdpHi : Udp.Encodes
      { addrs := .v4 (wire borrowedBareIpLoopbackOctets.val)
          (wire borrowedBareIpLoopbackOctets.val) (by decide) (by decide) }
      ⟨5000, 5001, wire [0x48#u8, 0x69#u8]⟩ (wire udpOut.val) := by
    simpa [payload, mkSlice_val] using hUdpEnc
  exact ⟨iface0, iface1, iface2, iface3, tcpHost, udpState,
    ss, s₁, s₂, s₃, s₄, s₅, sSync, s₆, s₇, s₈,
    hA, hB, mPre, mSynced, pkt, udpOut, buf, count, d,
    hNew, hCfg, hStart, hMtu0, hSrc40, hSrc60, hPay4Max, hPay6Max, hGen0,
    hAdd1, hAdd2, hNe, hBind1, hBind2, hColdCallSend, hSend, hPreLoc, hPreEnt,
    hRecvA5, hRecvB5, hSyncRun, hSyncMtu, hSyncLoc, hSyncEnt,
    hPoll1, hMtu6, hPoll2, hRecvA7, hRecvB7, hCnt2, hPref2, hRecvB8,
    hIpEnc, hIpPay, hDrop20, hDrop8Hi, hUdpHi⟩

#print axioms standard_borrowed_cold_udp_bare_ip_loopback_exchange
#print axioms concrete_borrowed_cold_udp_bare_ip_loopback_exchange_hi

end StackGlue.Poll
