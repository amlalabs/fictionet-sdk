import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeHeadlineApps
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeIngress

/-! # End-to-end borrowed `&mut [T]` bare-IP loopback UDP exchange

Composes the complete public borrowed-slice UDP loopback exchange without any
constructor, poll, parsed-packet, queue-write, or receive-success premise:

1. `InterfaceOf.new` and `InterfaceOf.configure` at standard `7172/6000`
   installing `192.0.2.1/32` over `bareIpLoopbackDevice`;
2. borrowed `Tcp.new`, `set_device_mtu`, `Udp.new`, and `SocketSet.new`;
3. `add_udp` twice (`hA ≠ hB`), `bind` twice (`portA ≠ portB`, nonzero), and
   nonempty `send_slice` (`0 < data.length ≤ 1452`);
4. negative check without polling: `recv_slice` yields `WouldBlock` on both
   handles and `¬ BorrowedUdpReceiveObserved`;
5. first actual `InterfaceOf.poll`: runs `sync_sockets_slow`, empty receive,
   `pull_phase`, and egress, emitting the IPv4+UDP frame into
   `bareIpLoopbackDevice` (`⟨[pkt], none⟩`) with `Ipv4Encodes` and `Udp.Encodes`
   witnesses;
6. second actual `InterfaceOf.poll`: receives `pkt` from `bareIpLoopbackDevice`,
   delivers the datagram into row 1's receive queue, empties the loopback queue
   to `⟨[], none⟩`, and runs idle egress;
7. negative check on sender handle `hA`: `recv_slice` yields `WouldBlock` and
   `¬ BorrowedUdpReceiveObserved`;
8. positive readback on destination handle `hB`: `recv_slice` returns exact
   length `data.length`, exact sent octets `buf.val.take count.val = data.val`,
   exact remote `192.0.2.1:portA`, exact local `some 192.0.2.1`,
   `BorrowedUdpReceiveObserved`, and a post-drain second `recv_slice` yields
   `WouldBlock`.

Also provides the concrete `"Hi"` (`[0x48#u8, 0x69#u8]`, ports `5000 -> 5001`,
`192.0.2.1`) instantiation alongside the general nonempty payload theorem. The
full-range zero-arrival UDP lifecycle headline remains distinct in
`PollPublicUdpBorrowedExchangeHeadline` and
`PollPublicUdpBorrowedExchangeHeadlineApps`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)
local notation:max "wire" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private abbrev borrowUdpSockMem := borrowUdpSocketsMemory .Off

private theorem row_of_same_table (s₁ s₂ : AppBorrowSockets) (h : sockets.UdpHandle) (idx : Usize)
    (hEnt : s₂.udp.entries = s₁.udp.entries)
    (hRow : sockets.udp.UdpSockets.row_of borrowUdpSockMem s₁.udp h = ok (.Ok idx)) :
    sockets.udp.UdpSockets.row_of borrowUdpSockMem s₂.udp h = ok (.Ok idx) := by
  unfold sockets.udp.UdpSockets.row_of at hRow ⊢
  rw [hEnt]
  exact hRow

/-- Complete end-to-end borrowed `&mut [T]` bare-IP loopback UDP exchange for
any nonempty payload (`0 < data.length ≤ 1452`, `data.length ≤ out.length`)
and distinct nonzero ports (`portA ≠ portB`), with zero poll-success or
receive-success premises, plus all positive and negative receive checks. -/
theorem standard_borrowed_udp_bare_ip_loopback_exchange
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource)
    (stamp : time.Instant) (portA portB : U16)
    (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16) (distinctPorts : portA ≠ portB)
    (data out : Slice U8) (nonempty : 0 < data.length)
    (fits : data.length ≤ 1452) (outFits : data.length ≤ out.length) :
    ∃ (iface0 iface1 iface2 iface3 : iface.InterfaceOf R0 MB0)
      (tcpHost : AppBorrowTcpHost) (udpState : AppBorrowUdpState)
      (ss s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ : AppBorrowSockets)
      (hA hB : sockets.UdpHandle) (pkt udpOut buf : Slice U8) (count : Usize)
      (d : FictionetSpec.Ip.Ipv4Datagram),
      -- Actual `InterfaceOf.new` and `InterfaceOf.configure` at `7172/6000` (`192.0.2.1/32`).
      iface.InterfaceOf.new R0 MB0 bareIpLoopbackDevice none sources ports
        ⟨[], none⟩ stamp = ok (some iface0, ⟨[], none⟩) ∧
      iface.InterfaceOf.configure iface0 bareIpLoopbackAddressing = ok (true, iface1) ∧
      -- Actual borrowed `&mut [T]` TCP, UDP, and `SocketSet.new` construction.
      StandardBorrowedSocketStart tcpHost udpState ss ∧
      -- Actual `add_udp` × 2, `bind` × 2, and nonempty `send_slice`.
      sockets.SocketSet.add_udp borrowTcpSocketsMemory borrowUdpSockMem ss = ok (.Ok hA, s₁) ∧
      sockets.SocketSet.add_udp borrowTcpSocketsMemory borrowUdpSockMem s₁ = ok (.Ok hB, s₂) ∧
      hA ≠ hB ∧
      borrowedUdpBind s₂ hA portA = ok (.Ok (), s₃) ∧
      borrowedUdpBind s₃ hB portB = ok (.Ok (), s₄) ∧
      borrowedUdpSend s₄ hA data ⟨⟨.V4 borrowedBareIpLoopbackOctets, portB⟩, none⟩ =
        ok (.Ok (), s₅) ∧
      -- Negative check (a): omitting `InterfaceOf.poll` yields `WouldBlock` on both handles.
      borrowedUdpRecv s₅ hA out = ok (.Err .WouldBlock, s₅, out) ∧
      borrowedUdpRecv s₅ hB out = ok (.Err .WouldBlock, s₅, out) ∧
      (∀ dest, ¬ BorrowedUdpReceiveObserved s₅ hA out dest data.val) ∧
      (∀ dest, ¬ BorrowedUdpReceiveObserved s₅ hB out dest data.val) ∧
      -- Poll 1: actual `InterfaceOf.poll` syncs and emits `pkt` to `bareIpLoopbackDevice`.
      iface.InterfaceOf.poll bareIpLoopbackDevice borrowTcpSocketsMemory borrowUdpSockMem
        iface1 iface1.now ⟨[], none⟩ s₅ = ok (.SocketStateChanged, iface2, ⟨[pkt], none⟩, s₆) ∧
      FictionetSpec.Ip.Ipv4Encodes d (wire pkt.val) ∧
      d.header.src.toNat = bareIpLoopbackCidr.address.val ∧
      d.header.dst.toNat = bareIpLoopbackCidr.address.val ∧
      d.header.protocol.toNat = 17 ∧
      d.payload = wire udpOut.val ∧
      (wire pkt.val).drop 20 = wire udpOut.val ∧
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
  obtain ⟨iface0, iface1, cfg⟩ := bare_ip_loopback_configured sources ports stamp
  obtain ⟨tcpHost, udpState, ss, start⟩ := standard_borrowed_socket_start
  have hRemoteValid : core.num.U32.from_be_bytes borrowedBareIpLoopbackOctets ≠ 0#u32 := by
    rw [borrowedBareIpLoopbackOctets_from_be_bytes]; decide
  obtain ⟨hA, hB, s₁, s₂, s₃, s₄, s₅, qTx, m, met, pay,
    hAdd1, hAdd2, hBind1, hBind2, hSend,
    _, _, _, _, hNe, hTcp5, hGen0, _, _, hUdpCnt5, _, _, _, hUdp5,
    hView5, hLoc5, hRem5, hPort5, hEnt5, hOct5,
    hRowA5, hRowB5, hRecvA5, hRecvB5, hNoObsB5⟩ :=
    standard_borrowed_udp_pair_send_without_poll start portA portB nonzeroA nonzeroB distinctPorts
      borrowedBareIpLoopbackOctets hRemoteValid data out nonempty fits
  have hNoObsA5 : ∀ dest, ¬ BorrowedUdpReceiveObserved s₅ hA out dest data.val := by
    intro dest
    have hRow0 : s₅.udp.udp.rows.val[(0#usize : Usize).val]? =
        some { concreteEmptySocket with port := portA, checked4 := .Held, tx := qTx } := by
      rw [hUdp5]; simp [mkSlice_val]
    exact borrowed_udp_empty_no_observation s₅ hA 0#usize _ out dest data.val hRowA5 hRow0 rfl
  obtain ⟨iface2, s₆, pkt, udpOut, d, p1⟩ :=
    borrowed_udp_loopback_poll1_egress cfg start hTcp5 hGen0 hUdpCnt5 hUdp5
      hView5 hLoc5 hRem5 hPort5 hEnt5 hOct5 fits
  obtain ⟨iface3, s₇, qTxEmpty, qRx1, mRx, metRx, payRx,
    hPoll2, hEnt7, _, hRows7, hRxView, hMRxLoc, hMRxRem, hMRxPort, hMRxEnt, hMRxOct⟩ :=
    borrowed_udp_loopback_poll2_ingress p1 distinctPorts nonzeroB fits
  have hRowA7 : sockets.udp.UdpSockets.row_of borrowUdpSockMem s₇.udp hA = ok (.Ok 0#usize) :=
    row_of_same_table s₅ s₇ hA 0#usize hEnt7 hRowA5
  have hRowB7 : sockets.udp.UdpSockets.row_of borrowUdpSockMem s₇.udp hB = ok (.Ok 1#usize) :=
    row_of_same_table s₅ s₇ hB 1#usize hEnt7 hRowB5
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
  exact ⟨iface0, iface1, iface2, iface3, tcpHost, udpState, ss, s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈,
    hA, hB, pkt, udpOut, buf, count, d,
    cfg.ifaceNew, cfg.ifaceConfigure, start, hAdd1, hAdd2, hNe, hBind1, hBind2, hSend,
    hRecvA5, hRecvB5, hNoObsA5, hNoObsB5,
    p1.poll1, p1.ipEnc, p1.ipSrc, p1.ipDst, p1.ipProto, p1.ipPay, p1.pktDrop20, p1.udpEnc,
    hPoll2, hRecvA7, hNoObsA7, hRecvB7, hCountEq, hPrefix, hObsB7, hRecvB8⟩

/-- Concrete `"Hi"` (`[0x48#u8, 0x69#u8]`) instantiation of the borrowed
`&mut [T]` bare-IP loopback UDP exchange (`192.0.2.1:5000 -> 192.0.2.1:5001`). -/
theorem concrete_borrowed_udp_bare_ip_loopback_exchange_hi
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource)
    (stamp : time.Instant) :
    let payload : Slice U8 := mkSlice [0x48#u8, 0x69#u8] (by simp)
    let outBuf : Slice U8 := mkSlice [0#u8, 0#u8, 0#u8, 0#u8] (by simp)
    ∃ (iface0 iface1 iface2 iface3 : iface.InterfaceOf R0 MB0)
      (tcpHost : AppBorrowTcpHost) (udpState : AppBorrowUdpState)
      (ss s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ : AppBorrowSockets)
      (hA hB : sockets.UdpHandle) (pkt udpOut buf : Slice U8) (count : Usize)
      (d : FictionetSpec.Ip.Ipv4Datagram),
      iface.InterfaceOf.new R0 MB0 bareIpLoopbackDevice none sources ports
        ⟨[], none⟩ stamp = ok (some iface0, ⟨[], none⟩) ∧
      iface.InterfaceOf.configure iface0 bareIpLoopbackAddressing = ok (true, iface1) ∧
      StandardBorrowedSocketStart tcpHost udpState ss ∧
      sockets.SocketSet.add_udp borrowTcpSocketsMemory borrowUdpSockMem ss = ok (.Ok hA, s₁) ∧
      sockets.SocketSet.add_udp borrowTcpSocketsMemory borrowUdpSockMem s₁ = ok (.Ok hB, s₂) ∧
      hA ≠ hB ∧
      borrowedUdpBind s₂ hA 5000#u16 = ok (.Ok (), s₃) ∧
      borrowedUdpBind s₃ hB 5001#u16 = ok (.Ok (), s₄) ∧
      borrowedUdpSend s₄ hA payload ⟨⟨.V4 borrowedBareIpLoopbackOctets, 5001#u16⟩, none⟩ =
        ok (.Ok (), s₅) ∧
      borrowedUdpRecv s₅ hA outBuf = ok (.Err .WouldBlock, s₅, outBuf) ∧
      borrowedUdpRecv s₅ hB outBuf = ok (.Err .WouldBlock, s₅, outBuf) ∧
      iface.InterfaceOf.poll bareIpLoopbackDevice borrowTcpSocketsMemory borrowUdpSockMem
        iface1 iface1.now ⟨[], none⟩ s₅ = ok (.SocketStateChanged, iface2, ⟨[pkt], none⟩, s₆) ∧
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
      Udp.Encodes
        { addrs := .v4 (wire borrowedBareIpLoopbackOctets.val)
            (wire borrowedBareIpLoopbackOctets.val) (by decide) (by decide) }
        ⟨5000, 5001, wire [0x48#u8, 0x69#u8]⟩ (wire udpOut.val) := by
  intro payload outBuf
  have hLenP : payload.length = 2 := by simp [payload, Slice.length, mkSlice_val]
  have hLenO : outBuf.length = 4 := by simp [outBuf, Slice.length, mkSlice_val]
  obtain ⟨iface0, iface1, iface2, iface3, tcpHost, udpState, ss, s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈,
    hA, hB, pkt, udpOut, buf, count, d,
    hNew, hCfg, hStart, hAdd1, hAdd2, hNe, hBind1, hBind2, hSend,
    hRecvA5, hRecvB5, _, _, hPoll1, hIpEnc, _, _, _, hIpPay, hDrop20, hUdpEnc,
    hPoll2, hRecvA7, _, hRecvB7, hCountEq, hPrefix, _, hRecvB8⟩ :=
    standard_borrowed_udp_bare_ip_loopback_exchange sources ports stamp 5000#u16 5001#u16
      (by decide) (by decide) (by decide) payload outBuf
      (by omega) (by omega) (by omega)
  have hCnt2 : count.val = 2 := by rw [hCountEq, hLenP]
  have hPref2 : buf.val.take 2 = [0x48#u8, 0x69#u8] := by
    rw [← hCnt2, hPrefix]; simp [payload, mkSlice_val]
  have hUdpHi : Udp.Encodes
      { addrs := .v4 (wire borrowedBareIpLoopbackOctets.val)
          (wire borrowedBareIpLoopbackOctets.val) (by decide) (by decide) }
      ⟨5000, 5001, wire [0x48#u8, 0x69#u8]⟩ (wire udpOut.val) := by
    simpa [payload, mkSlice_val] using hUdpEnc
  exact ⟨iface0, iface1, iface2, iface3, tcpHost, udpState, ss, s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈,
    hA, hB, pkt, udpOut, buf, count, d,
    hNew, hCfg, hStart, hAdd1, hAdd2, hNe, hBind1, hBind2, hSend,
    hRecvA5, hRecvB5, hPoll1, hPoll2, hRecvA7, hRecvB7, hCnt2, hPref2, hRecvB8,
    hIpEnc, hIpPay, hDrop20, hUdpHi⟩

#print axioms standard_borrowed_udp_bare_ip_loopback_exchange
#print axioms concrete_borrowed_udp_bare_ip_loopback_exchange_hi

end StackGlue.Poll
