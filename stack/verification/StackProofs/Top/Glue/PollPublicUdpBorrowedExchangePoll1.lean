import StackProofs.Top.Glue.PollUdpSentOwes
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeEgressCore
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Top.Glue.PollReceiveLoop
import StackProofs.Effect.Iface.PollResultOf
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Tx.TcpFirst
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.SendUdpIp

/-! # Poll 1: Borrowed bare-IP loopback UDP synchronization and egress

Executes the first actual `InterfaceOf.poll` call on the configured bare-IP
loopback interface with `bareIpLoopbackDevice` and the 2-row borrowed
`SocketSet` holding one queued outbound datagram on row 0: runs
`sync_sockets_slow`, empty `receive_frames`, `pull_phase`, and
`finish_frame_cycle`, emitting the exact IPv4+UDP frame into
`bareIpLoopbackDevice` (`⟨[pkt], none⟩`) with `Ipv4Encodes` and `Udp.Encodes`
witnesses and emptying row 0's transmit queue. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)
local notation:max "wire" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private abbrev borrowUdpMem := borrowUdpMemory .Off
private abbrev borrowUdpSockMem := borrowUdpSocketsMemory .Off
private abbrev BorrowRow := Socket (Slice Meta) (Slice U8)
private abbrev bMetaRead := borrowUdpMem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev bMetaWrite := borrowUdpMem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev bPayRead := borrowUdpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev bPayWrite := borrowUdpMem.coreconvertAsMutSelf_PayloadSliceU8Inst

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem thenOk2 {α β γ : Type} {run : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} {target : Result γ} (first : run = ok (a, b)) (rest : f a b = target) :
    (do let (x, y) ← run; f x y) = target := by
  rw [first, Std.bind_ok]; exact rest

private theorem thenOk4 {α β γ δ ε : Type} {run : Result (α × β × γ × δ)}
    {a : α} {b : β} {c : γ} {d : δ}
    {f : α → β → γ → δ → Result ε} {target : Result ε}
    (first : run = ok (a, b, c, d)) (rest : f a b c d = target) :
    (do let (x, y, z, w) ← run; f x y z w) = target := by
  rw [first, Std.bind_ok]; exact rest

theorem borrow_poll1_finish_cycle {R MB : Usize}
    (iface1 : iface.InterfaceOf R MB) (sPull : AppBorrowSockets)
    (qTx' : Queue (Slice Meta) (Slice U8)) (m : Meta) (met' : Slice Meta) (pay data : Slice U8)
    (portA portB : U16)
    (hLinkOwed : iface1.stack.link.owed_len = 0#usize)
    (hLinkDue : iface1.stack.link_due = core.num.U64.MAX)
    (hLastLe : iface1.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (hTurnFirst : iface1.stack.turn = .First)
    (hV4Len : iface1.stack.ip.host.v4_len = 1#usize)
    (hV4Head : iface1.stack.ip.host.v4.val[0]? = some bareIpLoopbackCidr)
    (hHop : iface1.stack.ip.host.config.hop_limit = 64#u8)
    (hLast4 : iface1.stack.ip.host.last4 = (0#u32, none))
    (hRedir : iface1.stack.ip.host.redirect4_set = false)
    (hR4 : iface1.stack.ip.host.routes4_len = 0#usize)
    (hR6 : iface1.stack.ip.host.routes6_len = 0#usize)
    (hIcmp : iface1.stack.ip.host.icmp.len = 0#usize)
    (hPmtu4 : iface1.stack.ip.host.has_pmtu4 = false)
    (hPmtu6 : iface1.stack.ip.host.has_pmtu6 = false)
    (hPayMax4 : iface1.stack.ip.host.payload_max.1 = 1480#u32)
    (hWant : iface1.stack.ip.host.want_wake = core.num.U64.MAX)
    (hIdWake : iface1.stack.ip.host.ident4_wake = 0#u64)
    (hReasm : iface1.stack.ip.reasm.earliest = core.num.U64.MAX)
    (hTcpRows : sPull.tcp.host.rows = Slice.new _)
    (hTcpOwed : sPull.tcp.host.owed_len = 0#usize)
    (hTcpDef : sPull.tcp.host.deferred_mask = 0#u8)
    (hTcpPrep : sPull.tcp.host.prepared = .Nothing)
    (hTcpDue0 : sPull.tcp.due_at = 0#u64)
    (hTcpIn : sPull.tcp.input = true)
    (hTcpPend : sPull.tcp.pending = false)
    (hTcpCall : sPull.tcp.called = false)
    (hTcpRep : sPull.tcp.reported = false)
    (hUdpCnt : sPull.udp.count = 2#usize)
    (hUdpRows : sPull.udp.udp.rows = mkSlice
      [{ concreteEmptySocket with port := portA, checked4 := .Held, tx := qTx' },
       { concreteEmptySocket with port := portB, checked4 := .Held }] (by simp))
    (hUdpTurn : sPull.udp.udp.turn = 0#usize)
    (hUdpSrc4 : sPull.udp.udp.source4 = bareIpLoopbackCidr.address)
    (hUdpS4 : sPull.udp.udp.size4_max = 1480#usize)
    (hUdpS6 : sPull.udp.udp.size6_max = 1460#usize)
    (hUdpSE : sPull.udp.udp.send_error = none)
    (hUdpDef : sPull.udp.udp.deferred_at = core.num.U64.MAX)
    (hUdpBoot : sPull.udp.udp.bootstrap = { mode := .Off, memory := () })
    (hView' : UdpQueue.View bMetaRead bPayRead qTx' [m] met' pay)
    (hLoc : m.local = .V4 (Array.repeat 4#usize 0#u8))
    (hRem : m.remote = .V4 borrowedBareIpLoopbackOctets) (hPort : m.port = portB)
    (hEnt : m.entry = .Outbound portA .Held 0#u8 none .Want)
    (hOct : UdpQueue.octetsOf pay.val m = data.val)
    (hMLen : m.len.val = data.length) (hFit : data.length ≤ 1452) :
    ∃ (link' : _) (hostNow : U64) (s₆ : AppBorrowSockets)
      (qTxEmpty : Queue (Slice Meta) (Slice U8)) (pkt udpOut : Slice U8)
      (d : FictionetSpec.Ip.Ipv4Datagram),
      (link' = iface1.stack.link ∨ ∃ t, link' = { iface1.stack.link with now := t }) ∧
      let st2 : Stack R MB :=
        { iface1.stack with
          link := link',
          ip := { iface1.stack.ip with host := { iface1.stack.ip.host with
            now := hostNow, last4 := (bareIpLoopbackCidr.address, some bareIpLoopbackCidr.address),
            last4_until := core.num.U64.MAX } },
          turn := .First }
      let iface2 : iface.InterfaceOf R MB := { iface1 with stack := st2 }
      iface.InterfaceOf.finish_frame_cycle true bareIpLoopbackDevice borrowTcpSocketsMemory
        borrowUdpSockMem iface1 iface1.now ⟨[], none⟩ sPull false false =
        ok (.SocketStateChanged, iface2, ⟨[pkt], none⟩, s₆) ∧
      s₆.config_gen = sPull.config_gen ∧
      s₆.tcp.host = sPull.tcp.host ∧
      s₆.tcp.due_at = 0#u64 ∧ s₆.tcp.input = false ∧ s₆.tcp.pending = false ∧
      s₆.tcp.called = false ∧ s₆.tcp.reported = false ∧ s₆.tcp.room_given = false ∧
      s₆.udp.entries = sPull.udp.entries ∧ s₆.udp.count = sPull.udp.count ∧
      s₆.udp.set = sPull.udp.set ∧
      s₆.udp.udp.send_error = none ∧ s₆.udp.udp.deferred_at = core.num.U64.MAX ∧
      s₆.udp.udp.turn = 1#usize ∧ qTxEmpty.len = 0#usize ∧
      s₆.udp.udp.rows = mkSlice
        [{ concreteEmptySocket with port := portA, checked4 := .Held, tx := qTxEmpty },
         { concreteEmptySocket with port := portB, checked4 := .Held }] (by simp) ∧
      pkt.length = 28 + data.length ∧ udpOut.length = 8 + data.length ∧
      (wire pkt.val).drop 20 = wire udpOut.val ∧
      FictionetSpec.Ip.Ipv4Encodes d (wire pkt.val) ∧
      d.header.ihl.toNat = 5 ∧ d.header.totalLength.toNat = 28 + data.length ∧
      d.header.df = true ∧ d.header.mf = false ∧ d.header.fragmentOffset.toNat = 0 ∧
      d.header.ttl.toNat = 64 ∧ d.header.protocol.toNat = 17 ∧
      d.header.src.toNat = bareIpLoopbackCidr.address.val ∧
      d.header.dst.toNat = bareIpLoopbackCidr.address.val ∧
      d.header.options = [] ∧ d.payload = wire udpOut.val ∧
      Udp.Encodes
        { addrs := .v4 (wire borrowedBareIpLoopbackOctets.val)
            (wire borrowedBareIpLoopbackOctets.val) (by decide) (by decide) }
        ⟨portA.val, portB.val, wire data.val⟩ (wire udpOut.val) ∧
      ∃ scratch : Slice U8, scratch.length = 8 + data.length ∧
        Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit borrowUdpMem
          { sPull.udp.udp with chosen := 0#usize } iface1.stack.last_now scratch =
          ok (s₆.udp.udp, udpOut) := by
  let rowA' : BorrowRow := { concreteEmptySocket with port := portA, checked4 := .Held, tx := qTx' }
  let rowB' : BorrowRow := { concreteEmptySocket with port := portB, checked4 := .Held }
  have hTxPos : 0 < rowA'.tx.len.val := by
    change 0 < qTx'.len.val; rw [hView'.len]; simp
  obtain ⟨link', _, hLinkShape, hLowerDrain⟩ := borrow_lower_drain_idle iface1.stack iface1.now
    ⟨[], none⟩ false hLinkOwed hLinkDue hLastLe hIdWake hIcmp hR4 hR6 hReasm hWant hPmtu4 hPmtu6
  let st1 : Stack R MB := { iface1.stack with link := link' }
  let iface1' : iface.InterfaceOf R MB := { iface1 with stack := st1 }
  have hDue : sockets.tcp.TcpSockets.egress_due borrowTcpSocketsMemory sPull.tcp iface1.stack.last_now =
      ok true := by
    unfold sockets.tcp.TcpSockets.egress_due
    rw [hTcpDue0]; exact congrArg ok (decide_eq_true (Nat.zero_le _))
  have hDueReady : sockets.tcp.TcpSockets.egress_due borrowTcpSocketsMemory
      { sPull.tcp with now := iface1.stack.last_now } iface1.stack.last_now = ok true := hDue
  have hWaiting : sockets.udp.UdpSockets.waiting borrowUdpSockMem sPull.udp = ok true := by
    have hCnt : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.count sPull.udp.udp.rows = ok 2#usize := by
      rw [hUdpRows]; exact borrow_rows_count2 rowA' rowB'
    have hR0 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row sPull.udp.udp.rows 0#usize = ok (some rowA') := by
      rw [hUdpRows]; exact borrow_rows_get0 rowA' rowB'
    have hTx0 : sockets.udp.UdpSockets.tx_len borrowUdpSockMem sPull.udp 0#usize = ok rowA'.tx.len := by
      unfold sockets.udp.UdpSockets.tx_len
      have hR0' : borrowUdpSockMem.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
          sPull.udp.udp.rows 0#usize = ok (some rowA') := hR0
      exact thenOk hR0' rfl
    have hGt : rowA'.tx.len > 0#usize := hTxPos
    have hL0 : sockets.udp.UdpSockets.first_waiting_loop borrowUdpSockMem sPull.udp 2#usize 0#usize = ok 0#usize := by
      rw [sockets.udp.UdpSockets.first_waiting_loop, ite_eq_left (by decide : (0#usize : Usize) < 2#usize)]
      apply thenOk hTx0; rw [ite_eq_left hGt]
    have hNe : (0#usize : Usize) ≠ core.num.Usize.MAX := by
      intro h
      have h0 : 0 = core.num.Usize.MAX.val := congrArg UScalar.val h
      have hMax : core.num.Usize.MAX.val = Usize.max := rfl
      have hGe := usize_max_ge_2; omega
    have hRows2 : sockets.udp.UdpSockets.rows borrowUdpSockMem sPull.udp = ok 2#usize := hCnt
    have hFW : sockets.udp.UdpSockets.first_waiting borrowUdpSockMem sPull.udp = ok 0#usize := by
      unfold sockets.udp.UdpSockets.first_waiting
      exact thenOk hRows2 hL0
    unfold sockets.udp.UdpSockets.waiting
    rw [hUdpCnt, ite_eq_right (by decide : ¬ (2#usize : Usize) = 0#usize)]
    apply thenOk hRows2
    rw [ite_eq_right (by decide : ¬ (2#usize : Usize) = 1#usize)]
    apply thenOk hFW
    exact congrArg ok (by simp [hNe])
  let sReady : AppBorrowSockets := { sPull with tcp := { sPull.tcp with now := iface1.stack.last_now } }
  let sAfterTcp : AppBorrowSockets := { sReady with tcp := { sReady.tcp with input := false, touched := true } }
  have hTcpTurn : iface.egress.InterfaceOf.tcp_turn true bareIpLoopbackDevice borrowTcpSocketsMemory
      borrowUdpSockMem iface1' iface1.now ⟨[], none⟩ sReady true false =
      ok (.Nothing, iface1', ⟨[], none⟩, sAfterTcp, false) := by
    have hPrepTcp : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        borrowTcpMemory sReady.tcp.host st1.last_now = ok (none, sReady.tcp.host) :=
      borrow_tcp_prepare_empty sReady.tcp.host st1.last_now hTcpRows hTcpOwed hTcpDef hTcpPrep
    have hPrepTcpIp : tx.Stack.prepare_tcp_ip borrowTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst
        iface1'.stack sReady.tcp.host = ok (.None, iface1'.stack, sReady.tcp.host) := by
      exact (StackEffect.Tx.PrepareTcpIp.idle hPrepTcp).run
    have hTcpStep : iface.egress.InterfaceOf.tcp_step true bareIpLoopbackDevice borrowTcpSocketsMemory
        borrowUdpSockMem iface1' iface1.now ⟨[], none⟩ sReady =
        ok (.Nothing, iface1', ⟨[], none⟩, sReady) := by
      unfold iface.egress.InterfaceOf.tcp_step
      rw [ite_eq_left rfl]
      exact thenOk hPrepTcpIp rfl
    have hLoop : iface.egress.InterfaceOf.tcp_turn_loop true bareIpLoopbackDevice borrowTcpSocketsMemory
        borrowUdpSockMem sReady iface1' iface1.now ⟨[], none⟩ true false =
        ok (iface1', ⟨[], none⟩, sReady, false, .Nothing) := by
      rw [iface.egress.InterfaceOf.tcp_turn_loop]
      exact thenOk hTcpStep rfl
    have hDone : sockets.tcp.TcpSockets.egress_done borrowTcpSocketsMemory sReady.tcp false =
        ok { sReady.tcp with input := false, touched := true } := by
      unfold sockets.tcp.TcpSockets.egress_done
      have hIn' : sReady.tcp.input = true := hTcpIn
      rw [hIn', ite_eq_left (by decide)]
    unfold iface.egress.InterfaceOf.tcp_turn
    apply thenOk hLoop
    apply thenOk hDone
    rfl
  -- Prepare UDP IP step & Emit UDP IP step.
  have h8 : HEADER.val = 8 := by unfold HEADER; rfl
  have h20 : (20#usize : Usize).val = 20 := rfl
  obtain ⟨udpLen, hUdpLenAdd, hUdpLenVal⟩ := Library.ok_of_spec
    (Usize.add_spec (x := HEADER) (y := m.len) (by have := usize_max_ge_6000; omega))
  have hUdpLen8 : udpLen.val = 8 + data.length := by omega
  obtain ⟨total, hTotalAdd, hTotalVal⟩ := Library.ok_of_spec
    (Usize.add_spec (x := 20#usize) (y := udpLen) (by have := usize_max_ge_6000; omega))
  have hTotal28 : total.val = 20 + udpLen.val := by omega
  have hPayLenOk : fictionet_interface_datagrams.length udpLen = ok (UScalar.cast .U32 udpLen) := by
    unfold fictionet_interface_datagrams.length
    have hNG : ¬ udpLen > UScalar.cast .Usize core.num.U32.MAX := by
      change ¬ (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val < udpLen.val
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt usize_max_ge_u32_max]
      have : core.num.U32.MAX.val = 4294967295 := rfl; omega
    simp only [lift, Std.bind_ok, ite_eq_right hNG]
  let payLen : U32 := UScalar.cast .U32 udpLen
  have hPayLenVal : payLen.val = 8 + data.length := by
    simp only [payLen, UScalar.cast_val_eq, hUdpLen8]
    have hMax : 2 ^ UScalarTy.U32.numBits = 4294967296 := rfl
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨bytes, _, hTxIpHdr⟩ := borrow_tx_ip_header_loopback st1 payLen hV4Len hV4Head
    hHop hLast4 hPmtu4 hPayMax4 (by omega)
  let req : fictionet_interface_datagrams.IpSend U32 Unit :=
    { source := .V4 borrowedBareIpLoopbackOctets, destination := .V4 borrowedBareIpLoopbackOctets,
      protocol := PROTOCOL, tos := 0#u8, hop_limit := none, df_mode := .Want,
      options := (), payload := payLen, receiver_limit := none, initializing := false }
  let plan : tx.IpPlan := { hdr_len := 20#usize, total, request := req }
  let uChosen : AppBorrowUdpState := { sAfterTcp.udp.udp with chosen := 0#usize }
  have hPrepUdpIp : tx.Stack.prepare_udp_ip borrowUdpMem st1 sAfterTcp.udp.udp =
      ok (.Emit plan, { st1 with turn := .Second }, uChosen) := by
    have hNext0 : Udp.next_sender borrowUdpMem sAfterTcp.udp.udp = ok (some 0#usize) :=
      borrow_udp_next_sender_zero sAfterTcp.udp.udp rowA' rowB' hUdpRows hUdpTurn hTxPos
    have hFirst0 : Udp.first borrowUdpMem sAfterTcp.udp.udp 0#usize = ok (some m) := by
      unfold Udp.first
      have hR0 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row sAfterTcp.udp.udp.rows 0#usize = ok (some rowA') := by
        change borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row sPull.udp.udp.rows 0#usize = _
        rw [hUdpRows]; exact borrow_rows_get0 rowA' rowB'
      exact thenOk hR0 (UdpQueue.front_view bMetaRead bMetaWrite bPayRead bPayWrite hView')
    have hUnspec : unspecified_source borrowUdpMem m sAfterTcp.udp.udp.bootstrap = ok false := by
      unfold unspecified_source; rw [show sAfterTcp.udp.udp.bootstrap = _ from hUdpBoot]
      simp [hEnt]
    have hSendable : Udp.sendable borrowUdpMem sAfterTcp.udp.udp m = ok true :=
      borrow_udp_sendable_held sAfterTcp.udp.udp m portA hUdpS4 hUdpS6 hRem hEnt (by omega)
    have hRes : resolved m.local sAfterTcp.udp.udp.source4 sAfterTcp.udp.udp.source6 =
        ok (.V4 borrowedBareIpLoopbackOctets) := by
      have hZero : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
        apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide
      have hToBe : core.num.U32.to_be_bytes bareIpLoopbackCidr.address = borrowedBareIpLoopbackOctets := by
        apply Std.Array.ext; rw [CodecMeaning.u32_to_be_bytes]; rfl
      unfold resolved addresses.Address.v4
      rw [hLoc, show sAfterTcp.udp.udp.source4 = bareIpLoopbackCidr.address from hUdpSrc4]
      simp [lift, hZero, hToBe]
    have hSendOf : send_of (.V4 borrowedBareIpLoopbackOctets) m.remote m.entry udpLen false = ok req := by
      unfold send_of; rw [hEnt, hRem]; exact thenOk hPayLenOk rfl
    have hUdpPrep : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        borrowUdpMem sAfterTcp.udp.udp st1.last_now =
        ok (some { len := udpLen, requested := req, least := 0#usize }, uChosen) := by
      unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      have hSE : sAfterTcp.udp.udp.send_error = none := hUdpSE
      have hDef : sAfterTcp.udp.udp.deferred_at = core.num.U64.MAX := hUdpDef
      rw [hSE]
      apply thenOk2 (a := sAfterTcp.udp.udp) (b := some 0#usize) (by
        rw [hDef, ite_eq_left rfl]; exact thenOk hNext0 rfl)
      apply thenOk hFirst0
      apply thenOk hUnspec
      rw [ite_eq_right (by decide)]
      apply thenOk hSendable
      rw [ite_eq_left rfl]
      apply thenOk hRes
      apply thenOk hUdpLenAdd
      apply thenOk hSendOf
      rfl
    exact (StackEffect.Tx.PrepareUdpIp.emit hUdpPrep ((StackEffect.Tx.tx_ip_header_turn _ .Second _).symm.trans hTxIpHdr) hTotalAdd).run
  let dummyFrame : Slice U8 := Slice.from (List.replicate total.val 0#u8)
    (by rw [List.length_replicate]; scalar_tac)
  have hDummyLen : dummyFrame.len = total := by
    apply UScalar.eq_of_val_eq; simp [dummyFrame, Slice.len, Slice.from_val]
  obtain ⟨buf, put, _, hTxDev, hBufLen', _, _, _⟩ := bare_ip_loopback_round_trip iface1.now dummyFrame
  rw [hDummyLen] at hTxDev hBufLen'
  obtain ⟨pkt, udpOut, qTxEmpty, hostNow, d, hEmitIp, hQEmptyLen, hPktLen, hUdpOutLen,
    hDrop20, hIpEnc, hIhl, hTot, hDf, hMf, hFrag, hTtl, hProto, hSrc, hDst, hOpts, hPay, hUdpEnc, hNativeEmit⟩ :=
    borrow_emit_udp_ip_loopback st1 uChosen rowA' rowB' m met' pay data buf portA portB
      payLen udpLen total hUdpRows rfl hUdpSrc4 hUdpBoot hView' hLoc hRem hPort hEnt hOct
      hFit hUdpLen8 hTotal28 hBufLen' hV4Len hV4Head hHop hLast4 hRedir hR4 hPmtu4
  let ip2 : StackEffect.StackIp R MB :=
    { st1.ip with host := { st1.ip.host with
        now := hostNow, last4 := (bareIpLoopbackCidr.address, some bareIpLoopbackCidr.address),
        last4_until := core.num.U64.MAX } }
  let st2 : Stack R MB := { st1 with ip := ip2, turn := .First }
  let iface2 : iface.InterfaceOf R MB := { iface1 with stack := st2 }
  let rowAEmpty : BorrowRow := { rowA' with tx := qTxEmpty }
  let uAfter : AppBorrowUdpState :=
    { uChosen with rows := mkSlice [rowAEmpty, rowB'] (by simp), turn := 1#usize, chosen := core.num.Usize.MAX }
  let sAfterUdp : AppBorrowSockets := { sAfterTcp with udp := { sAfterTcp.udp with udp := uAfter } }
  have hSendUdpIp : iface.egress.InterfaceOf.send_udp_ip bareIpLoopbackDevice borrowTcpSocketsMemory
      borrowUdpSockMem { st1 with turn := .Second } { sAfterTcp with udp := { sAfterTcp.udp with udp := uChosen } }
      plan iface1.now ⟨[], none⟩ = ok (true, st2, sAfterUdp, ⟨[pkt], none⟩) := by
    have hGe : buf.len ≥ plan.total := by change buf.len ≥ total; rw [hBufLen']
    have hEmit' : tx.Stack.emit_udp_ip borrowUdpSockMem.fictionet_layer_udpmemoryMemoryInst
        { st1 with turn := .Second } uChosen plan buf = ok (st2, uAfter, pkt) := hEmitIp
    have hPutEq : put (some pkt) = ⟨[], some pkt⟩ := by
      have hTx := hTxDev
      dsimp only [bareIpLoopbackDevice] at hTx
      exact congrFun (congrArg Prod.snd (Result.ok_injective hTx)).symm (some pkt)
    have hLent : iface.egress.lent bareIpLoopbackDevice ⟨[], none⟩ iface1.now plan.total =
        ok (some buf, fun o1 => put (some (match o1 with | some s1 => s1 | none => buf))) := by
      unfold iface.egress.lent
      apply thenOk2 hTxDev
      change (if buf.len ≥ plan.total then _ else _) = _
      rw [ite_eq_left hGe]
      exact congrArg (fun f => ok (some buf, f)) (funext fun o1 => by cases o1 <;> rfl)
    exact (StackEffect.Tx.SendUdpIp.sent hLent hEmit' (by dsimp only; rw [hPutEq]; rfl)).run
  have hUdpStep1 : iface.egress.InterfaceOf.udp_step true bareIpLoopbackDevice borrowTcpSocketsMemory
      borrowUdpSockMem iface1' iface1.now ⟨[], none⟩ sAfterTcp =
      ok (.Sent, iface2, ⟨[pkt], none⟩, sAfterUdp) := by
    unfold iface.egress.InterfaceOf.udp_step
    rw [ite_eq_left rfl]
    have hPrep' : tx.Stack.prepare_udp_ip borrowUdpSockMem.fictionet_layer_udpmemoryMemoryInst
        iface1'.stack sAfterTcp.udp.udp = ok (.Emit plan, { st1 with turn := .Second }, uChosen) := hPrepUdpIp
    apply thenOk hPrep'
    apply thenOk hSendUdpIp
    rfl
  have hUdpStep2 : iface.egress.InterfaceOf.udp_step true bareIpLoopbackDevice borrowTcpSocketsMemory
      borrowUdpSockMem iface2 iface1.now ⟨[pkt], none⟩ sAfterUdp =
      ok (.Nothing, iface2, ⟨[pkt], none⟩, sAfterUdp) := by
    have hNextNone : Udp.next_sender borrowUdpMem uAfter = ok none :=
      borrow_udp_next_sender_none uAfter rowAEmpty rowB' rfl (by change (1#usize : Usize).val < 2; decide)
        hQEmptyLen rfl
    have hPrepNone : tx.Stack.prepare_udp_ip borrowUdpMem st2 uAfter = ok (.None, st2, uAfter) := by
      have hSE : uAfter.send_error = none := hUdpSE
      have hDef : uAfter.deferred_at = core.num.U64.MAX := hUdpDef
      have hUdpNone : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          borrowUdpMem uAfter st2.last_now = ok (none, uAfter) := by
        unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        rw [hSE]
        apply thenOk2 (a := uAfter) (b := none) (by rw [hDef, ite_eq_left rfl]; exact thenOk hNextNone rfl)
        rfl
      exact (StackEffect.Tx.PrepareUdpIp.idle hUdpNone).run
    unfold iface.egress.InterfaceOf.udp_step
    rw [ite_eq_left rfl]
    have hP' : tx.Stack.prepare_udp_ip borrowUdpSockMem.fictionet_layer_udpmemoryMemoryInst
        iface2.stack sAfterUdp.udp.udp = ok (.None, st2, uAfter) := hPrepNone
    exact thenOk hP' rfl
  have hUdpTurn : iface.egress.InterfaceOf.udp_turn true bareIpLoopbackDevice borrowTcpSocketsMemory
      borrowUdpSockMem iface1' iface1.now ⟨[], none⟩ sAfterTcp false false =
      ok (.Nothing, iface2, ⟨[pkt], none⟩, sAfterUdp, true) := by
    have hL2 : iface.egress.InterfaceOf.udp_turn_loop true bareIpLoopbackDevice borrowTcpSocketsMemory
        borrowUdpSockMem sAfterUdp iface2 iface1.now ⟨[pkt], none⟩ false true =
        ok (iface2, ⟨[pkt], none⟩, sAfterUdp, true, .Nothing) := by
      rw [iface.egress.InterfaceOf.udp_turn_loop]
      exact thenOk4 hUdpStep2 rfl
    have hL1 : iface.egress.InterfaceOf.udp_turn_loop true bareIpLoopbackDevice borrowTcpSocketsMemory
        borrowUdpSockMem sAfterTcp iface1' iface1.now ⟨[], none⟩ false false =
        ok (iface2, ⟨[pkt], none⟩, sAfterUdp, true, .Nothing) := by
      rw [iface.egress.InterfaceOf.udp_turn_loop]
      apply thenOk4 hUdpStep1
      rw [ite_eq_right (by decide)]
      exact hL2
    unfold iface.egress.InterfaceOf.udp_turn
    exact thenOk hL1 rfl
  have hTurn : iface.egress.InterfaceOf.turn true bareIpLoopbackDevice borrowTcpSocketsMemory
      borrowUdpSockMem iface1' iface1.now ⟨[], none⟩ sReady (true, true) false =
      ok (.Nothing, iface2, ⟨[pkt], none⟩, sAfterUdp, true) := by
    have hTcpFirst : tx.Stack.tcp_first iface1'.stack = ok true := by
      simp only [StackEffect.Tx.tcp_first_eq]; change (match iface1.stack.turn with | _ => _) = _; rw [hTurnFirst]
    unfold iface.egress.InterfaceOf.turn
    apply thenOk hTcpFirst
    rw [ite_eq_left rfl]
    apply thenOk (a := (iface1', ⟨[], none⟩, sAfterTcp, false, iface.Went.Nothing)) (by
      rw [ite_eq_left rfl]; exact thenOk hTcpTurn rfl)
    exact (show (if true then iface.egress.InterfaceOf.udp_turn true bareIpLoopbackDevice borrowTcpSocketsMemory
        borrowUdpSockMem iface1' iface1.now ⟨[], none⟩ sAfterTcp false false
      else ok (.Nothing, iface1', ⟨[], none⟩, sAfterTcp, false)) = _ by
      rw [ite_eq_left rfl]; exact hUdpTurn)
  have hRound1 : egressRound true false false bareIpLoopbackDevice iface1.now borrowTcpSocketsMemory
      borrowUdpSockMem ⟨iface1', ⟨[], none⟩, sPull⟩ false =
      ok (.stop ⟨iface2, ⟨[pkt], none⟩, sAfterUdp⟩ true (.quiet false)) := by
    unfold egressRound egressRoundBody
    simp only [StackEffect.last_now_eq]
    have hSE : core.option.Option.is_none sPull.udp.udp.send_error = true := by
      rw [hUdpSE]; rfl
    apply thenOk (a := iface1'.stack.last_now) rfl
    apply thenOk (a := true) (by rw [ite_eq_right (by decide)]; exact hDueReady)
    apply thenOk2 (a := sPull.udp) (b := true) (by
      rw [ite_eq_right (by decide)]
      apply thenOk (a := true) (by rw [ite_eq_left hSE]; exact hWaiting)
      rfl)
    rw [ite_eq_left (by decide)]
    have owes : StackEffect.owesNow iface2.stack = false := udp_step_sent_owes_nothing hUdpStep1 hIcmp
    have noWake : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
        borrowUdpMem sAfterUdp.udp.udp = ok core.num.U64.MAX := by
      have hNextNone : Udp.next_sender borrowUdpMem uAfter = ok none :=
        borrow_udp_next_sender_none uAfter rowAEmpty rowB' rfl (by change (1#usize : Usize).val < 2; decide)
          hQEmptyLen rfl
      have hDef : uAfter.deferred_at = core.num.U64.MAX := hUdpDef
      change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake borrowUdpMem uAfter = _
      unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
      simp [hDef, hNextNone]
    exact thenOk hTurn (thenOk (StackEffect.goesOn_later owes noWake (by decide)) rfl)
  have hEgressUntil := egress_phase_of_run (driver := bareIpLoopbackDevice) (now := iface1.now)
    (tcp := borrowTcpSocketsMemory) (udp := borrowUdpSockMem)
    (isIp := true) (udpEmpty := false) (tcpIdle := false)
    (start := ⟨iface1, ⟨[], none⟩, sPull⟩) (before := false)
    ⟨_, _, .ready hLowerDrain (.stop hRound1), rfl, rfl⟩
  let ep6 : U64 := if sAfterUdp.tcp.room_given
    then core.num.U64.wrapping_add sAfterUdp.tcp.epoch 1#u64 else sAfterUdp.tcp.epoch
  let s₆ : AppBorrowSockets := { sAfterUdp with
    tcp := { sAfterUdp.tcp with
      touched := false, called := false, reported := false, epoch := ep6, room_given := false }
    arrived_changed := false }
  have hFinishEgress : sockets.upper.SocketSet.finish_egress_poll borrowTcpSocketsMemory
      borrowUdpSockMem sAfterUdp = ok (sAfterUdp.arrived_changed, s₆) := by
    unfold sockets.upper.SocketSet.finish_egress_poll
    have hT : sAfterUdp.tcp.touched = true := rfl
    have hP : sAfterUdp.tcp.pending = false := hTcpPend
    have hC : sAfterUdp.tcp.called = false := hTcpCall
    have hR : sAfterUdp.tcp.reported = false := hTcpRep
    rw [hT, ite_eq_left rfl]
    have hPair : (if sAfterUdp.tcp.room_given = true
        then do let i ← lift (core.num.U64.wrapping_add sAfterUdp.tcp.epoch 1#u64); ok (i, false)
        else ok (sAfterUdp.tcp.epoch, sAfterUdp.tcp.room_given)) = ok (ep6, false) := by
      cases hRg : sAfterUdp.tcp.room_given <;> simp [ep6, hRg, lift]
    apply thenOk hPair
    rw [hP, hC, hR]
    simp only [Bool.or_self, Bool.or_false]
    rfl
  have hEgressLoop : iface.egress.InterfaceOf.egress_loop true bareIpLoopbackDevice
      borrowTcpSocketsMemory borrowUdpSockMem iface1 iface1.now ⟨[], none⟩ sPull false false =
      ok (true, iface2, ⟨[pkt], none⟩, sAfterUdp) := by
    unfold iface.egress.InterfaceOf.egress_loop iface.egress.InterfaceOf.egress_with_udp iface.egress.InterfaceOf.egress_for_queues
    simp only [StackEffect.last_now_eq]
    rw [ite_eq_right (by decide)]
    apply thenOk (a := iface1.stack.last_now) rfl
    apply thenOk hDue
    rw [ite_eq_left rfl]
    apply thenOk2 (a := (true, false)) (b := (iface2, ⟨[pkt], none⟩, sAfterUdp)) hEgressUntil
    exact (show (if false = true then (do
        let (self2, device2, socket_set2) ←
          iface.egress.InterfaceOf.resume_egress true false false bareIpLoopbackDevice borrowTcpSocketsMemory
            borrowUdpSockMem iface2 iface1.now ⟨[pkt], none⟩ sAfterUdp
        ok (true, self2, device2, socket_set2))
      else ok (true, iface2, ⟨[pkt], none⟩, sAfterUdp)) = _ from ite_eq_right (by decide))
  have hFinishCycle : iface.InterfaceOf.finish_frame_cycle true bareIpLoopbackDevice
      borrowTcpSocketsMemory borrowUdpSockMem iface1 iface1.now ⟨[], none⟩ sPull false false =
      ok (.SocketStateChanged, iface2, ⟨[pkt], none⟩, s₆) := by
    unfold iface.InterfaceOf.finish_frame_cycle
    simp only [StackEffect.poll_result_of_eq]
    apply thenOk4 hEgressLoop
    apply thenOk2 hFinishEgress
    rw [ite_eq_left (Bool.true_or _), Std.bind_ok]
  exact ⟨link', hostNow, s₆, qTxEmpty, pkt, udpOut, d, hLinkShape, hFinishCycle,
    rfl, rfl, hTcpDue0, rfl, hTcpPend, rfl, rfl, rfl, rfl, rfl, rfl,
    hUdpSE, hUdpDef, rfl, hQEmptyLen, rfl,
    hPktLen, hUdpOutLen, hDrop20, hIpEnc, hIhl, hTot, hDf, hMf, hFrag, hTtl, hProto,
    hSrc, hDst, hOpts, hPay, hUdpEnc, hNativeEmit⟩

/-- Exact post-Poll-1 state readback carried into Poll 2 (ingress). -/
structure Poll1EgressOut (iface1 iface2 : iface.InterfaceOf R0 MB0)
    (s₅ s₆ : AppBorrowSockets) (pkt udpOut : Slice U8) (data : Slice U8)
    (portA portB : U16) (d : FictionetSpec.Ip.Ipv4Datagram) : Prop where
  poll1 : iface.InterfaceOf.poll bareIpLoopbackDevice borrowTcpSocketsMemory
      (borrowUdpSocketsMemory .Off) iface1 iface1.now ⟨[], none⟩ s₅ =
    ok (.SocketStateChanged, iface2, ⟨[pkt], none⟩, s₆)
  nowEq : iface2.now = iface1.now
  changedFalse : iface2.changed = false
  mediumIp : iface2.stack.link.medium = .Ip
  receiveLimit : iface2.stack.link.receive_limit = core.num.Usize.MAX
  linkOwedLen : iface2.stack.link.owed_len = 0#usize
  linkOwedUpLen : iface2.stack.link.owed_up_len = 0#usize
  linkDue : iface2.stack.link.due = core.num.U64.MAX
  linkArpDue : iface2.stack.link.arp_due = core.num.U64.MAX
  stackLinkDue : iface2.stack.link_due = core.num.U64.MAX
  lastNowEq : iface2.stack.last_now = iface1.stack.last_now
  lastNowLeMax : iface2.stack.last_now ≤ facade.MAX_INSTANT_MS
  configGenEq : s₆.config_gen = iface2.stack.config_gen
  generationEq : iface2.stack.generation = iface2.stack.ip.host.six.changes
  turnFirst : iface2.stack.turn = .First
  ipConfig : iface2.stack.ip.host.config = initStackIpConfig 1500#usize true
  ipV4Len : iface2.stack.ip.host.v4_len = 1#usize
  ipV4Head : iface2.stack.ip.host.v4.val[0]? = some bareIpLoopbackCidr
  ipV6Len : iface2.stack.ip.host.v6_len = 0#usize
  ipIcmpLen : iface2.stack.ip.host.icmp.len = 0#usize
  ipRoutes4Len : iface2.stack.ip.host.routes4_len = 0#usize
  ipRoutes6Len : iface2.stack.ip.host.routes6_len = 0#usize
  ipHasPmtu4 : iface2.stack.ip.host.has_pmtu4 = false
  ipHasPmtu6 : iface2.stack.ip.host.has_pmtu6 = false
  ipWantWake : iface2.stack.ip.host.want_wake = core.num.U64.MAX
  ipIdent4Wake : iface2.stack.ip.host.ident4_wake = 0#u64
  ipGroups4Len : iface2.stack.ip.host.groups4_len = 0#usize
  ipAcquiring4 : iface2.stack.ip.host.acquiring4 = .No
  ipReasmEarliest : iface2.stack.ip.reasm.earliest = core.num.U64.MAX
  tcpRows : s₆.tcp.host.rows = Slice.new _
  tcpOwedLen : s₆.tcp.host.owed_len = 0#usize
  tcpDefMask : s₆.tcp.host.deferred_mask = 0#u8
  tcpPrep : s₆.tcp.host.prepared = .Nothing
  tcpRepOwed : s₆.tcp.host.reports_owed = false
  tcpDueAt : s₆.tcp.due_at = 0#u64
  tcpInput : s₆.tcp.input = false
  tcpPending : s₆.tcp.pending = false
  tcpCalled : s₆.tcp.called = false
  tcpReported : s₆.tcp.reported = false
  tcpRoomGiven : s₆.tcp.room_given = false
  udpEntriesEq : s₆.udp.entries = s₅.udp.entries
  udpCountEq : s₆.udp.count = s₅.udp.count
  udpSetEq : s₆.udp.set = s₅.udp.set
  udpSendErr : s₆.udp.udp.send_error = none
  udpDeferredAt : s₆.udp.udp.deferred_at = core.num.U64.MAX
  udpTurn : s₆.udp.udp.turn = 1#usize
  udpRows : ∃ qTxEmpty, qTxEmpty.len = 0#usize ∧
    s₆.udp.udp.rows = mkSlice
      [{ concreteEmptySocket with port := portA, checked4 := .Held, tx := qTxEmpty },
       { concreteEmptySocket with port := portB, checked4 := .Held }] (by simp)
  pktLen : pkt.length = 28 + data.length
  udpOutLen : udpOut.length = 8 + data.length
  pktDrop20 : (wire pkt.val).drop 20 = wire udpOut.val
  ipEnc : FictionetSpec.Ip.Ipv4Encodes d (wire pkt.val)
  ipIhl : d.header.ihl.toNat = 5
  ipTot : d.header.totalLength.toNat = 28 + data.length
  ipDf : d.header.df = true
  ipMf : d.header.mf = false
  ipFrag : d.header.fragmentOffset.toNat = 0
  ipTtl : d.header.ttl.toNat = 64
  ipProto : d.header.protocol.toNat = 17
  ipSrc : d.header.src.toNat = bareIpLoopbackCidr.address.val
  ipDst : d.header.dst.toNat = bareIpLoopbackCidr.address.val
  ipOpts : d.header.options = []
  ipPay : d.payload = wire udpOut.val
  udpEnc : Udp.Encodes
    { addrs := .v4 (wire borrowedBareIpLoopbackOctets.val) (wire borrowedBareIpLoopbackOctets.val)
        (by decide) (by decide) }
    ⟨portA.val, portB.val, wire data.val⟩ (wire udpOut.val)

/-- First `InterfaceOf.poll` call on the configured bare-IP loopback interface
and 2-row borrowed socket set with one queued outbound datagram on row 0. -/
theorem borrowed_udp_loopback_poll1_egress
    {s0 iface1 : iface.InterfaceOf R0 MB0}
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {stamp : time.Instant}
    (cfg : BareIpLoopbackConfigured s0 iface1 sources ports stamp)
    {tcpHost : AppBorrowTcpHost} {udpState : AppBorrowUdpState} {ss s₅ : AppBorrowSockets}
    (start : StandardBorrowedSocketStart tcpHost udpState ss)
    {qTx : Queue (Slice Meta) (Slice U8)} {m : Meta} {met : Slice Meta} {pay data : Slice U8}
    {portA portB : U16}
    (hTcpEq : s₅.tcp = ss.tcp)
    (hConfigGen0 : s₅.config_gen = 0#u64)
    (hUdpCount : s₅.udp.count = 2#usize)
    (hUdpState : s₅.udp.udp = { ss.udp.udp with
      rows := mkSlice [{ concreteEmptySocket with port := portA, checked4 := .Held, tx := qTx },
                       { concreteEmptySocket with port := portB, checked4 := .Held }] (by simp) })
    (view : UdpQueue.View bMetaRead bPayRead qTx [m] met pay)
    (hLoc : m.local = .V4 (Array.repeat 4#usize 0#u8))
    (hRem : m.remote = .V4 borrowedBareIpLoopbackOctets) (hPort : m.port = portB)
    (hEnt : m.entry = .Outbound portA .Held 0#u8 none .Want)
    (hOct : UdpQueue.octetsOf pay.val m = data.val)
    (hFit : data.length ≤ 1452) :
    ∃ iface2 s₆ pkt udpOut d,
      Poll1EgressOut iface1 iface2 s₅ s₆ pkt udpOut data portA portB d := by
  have hMLen : m.len.val = data.length := by
    have hO : (UdpQueue.octetsOf pay.val m).length = data.val.length := congrArg List.length hOct
    rcases view.layout with ⟨u', w', hs⟩
    have hS := hs.split; simp only [List.map_nil] at hS
    have hFits := hs.fits
    cases u' with
    | nil => exact (hs.nonempty rfl).elim
    | cons r rs =>
      simp only [List.cons_append, List.cons.injEq] at hS; obtain ⟨rfl, -⟩ := hS
      have hPL : pay.val.length = pay.length := rfl
      have hDL : data.val.length = data.length := rfl
      have := UdpRing.lastEnd_ge (UdpQueue.run m) rs hs.contig; dsimp [UdpQueue.run] at this hFits
      simp only [UdpQueue.octetsOf, List.length_take, List.length_drop,
        Nat.min_eq_left (by omega : m.len.val ≤ pay.val.length - m.offset.val)] at hO
      omega
  have hTcpEqC : (clockedSockets s₅ iface1.stack.last_now).tcp = { ss.tcp with now := iface1.stack.last_now } := by
    change { s₅.tcp with now := iface1.stack.last_now } = _
    rw [hTcpEq]
  obtain ⟨qTx', met', sSync, hSyncRun, hSyncGen, _, _, hSyncTcp, hSyncSet, hSyncEnt, hSyncCnt,
    _, _, hSyncUdp, hView', hOct'⟩ :=
    borrow_sync_sockets_slow (s₅ := clockedSockets s₅ iface1.stack.last_now) cfg
      (by rw [clockedSockets_udp, hUdpState]) (by rw [clockedSockets_config_gen, hConfigGen0])
      (by rw [clockedSockets_udp, hUdpState]; exact start.udpDeferredAt)
      (by rw [hTcpEqC]; exact start.tcpMtu)
      (by rw [hTcpEqC]; exact start.tcpDeferredMask)
      view hLoc hRem hEnt
  have hM'Eq : ({ m with entry := .Outbound portA .Held 0#u8 none .Want } : Meta) = m := by
    cases m; simp only at hEnt; subst hEnt; rfl
  rw [hM'Eq] at hView' hOct'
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
      cfg.generationEq (by rw [hSyncTcp, hTcpEqC]; exact start.tcpReportsOwed)
      (by rw [hSyncCnt]; exact hUdpCount) (by rw [hSyncUdp])
      (by rw [hSyncUdp, hUdpState]; exact start.udpTurn)
      (by rw [hSyncUdp, hUdpState]; exact start.udpSendErr)
      (by rw [hSyncUdp, hUdpState]; exact start.udpDeferredAt)
      (by rw [hSyncUdp, hUdpState]; exact start.udpBootstrap)
      (by rw [hSyncUdp]) (by rw [hSyncUdp]) hTxPos
      (UdpQueue.front_view bMetaRead bMetaWrite bPayRead bPayWrite hView')
      hRem hEnt (by omega)
  have hPullRun2 : iface.InterfaceOf.pull_phase borrowTcpSocketsMemory borrowUdpSockMem iface1 sPull =
      ok (false, iface1, sPull) := by
    apply borrow_pull_phase_queued cfg.linkOwedUpLen cfg.stackLinkDue cfg.lastNowLeMax
      cfg.generationEq (by rw [hSyncTcp, hTcpEqC]; exact start.tcpReportsOwed)
      (by rw [hSyncCnt]; exact hUdpCount) (by rw [hSyncUdp])
      (by rw [hSyncUdp, hUdpState]; exact start.udpTurn)
      (by rw [hSyncUdp, hUdpState]; exact start.udpSendErr)
      (by rw [hSyncUdp, hUdpState]; exact start.udpDeferredAt)
      (by rw [hSyncUdp, hUdpState]; exact start.udpBootstrap)
      (by rw [hSyncUdp]) (by rw [hSyncUdp]) hTxPos
      (UdpQueue.front_view bMetaRead bMetaWrite bPayRead bPayWrite hView')
      hRem hEnt (by omega)
  obtain ⟨link', hostNow, s₆, qTxEmpty, pkt, udpOut, d, hLinkShape, hFinishCycle,
    hGen6, hTcpHost6, hDue6, hIn6, hPend6, hCall6, hRep6, hRg6, hEnt6, hCnt6, hSet6,
    hSE6, hDef6, hTurn6, hQEmptyLen, hRows6,
    hPktLen, hUdpOutLen, hDrop20, hIpEnc, hIhl, hTot, hDf, hMf, hFrag, hTtl, hProto,
    hSrc, hDst, hOpts, hPay, hUdpEnc, _⟩ :=
    borrow_poll1_finish_cycle iface1 sPull qTx' m met' pay data portA portB
      cfg.linkOwedLen cfg.stackLinkDue cfg.lastNowLeMax cfg.turnEq cfg.ipV4Len cfg.ipV4Head
      (by rw [cfg.ipConfig]; rfl) cfg.ipLast4 cfg.ipRedirect4 cfg.ipRoutes4Len cfg.ipRoutes6Len
      cfg.ipIcmpLen cfg.ipHasPmtu4 cfg.ipHasPmtu6 cfg.ipPayloadMax4 cfg.ipWantWake
      cfg.ipIdent4Wake cfg.ipReasmEarliest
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
      hView' hLoc hRem hPort hEnt (hOct'.trans hOct) hMLen hFit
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
  refine ⟨iface2, s₆, pkt, udpOut, d,
    hPoll1, rfl, cfg.changedFalse, hLinkMed, hLinkRL, hLinkOL, hLinkOUL, hLinkDue, hLinkArpDue,
    cfg.stackLinkDue, rfl, cfg.lastNowLeMax,
    hGen6.trans hSyncGen, cfg.generationEq, rfl, cfg.ipConfig, cfg.ipV4Len, cfg.ipV4Head, cfg.ipV6Len,
    cfg.ipIcmpLen, cfg.ipRoutes4Len, cfg.ipRoutes6Len, cfg.ipHasPmtu4, cfg.ipHasPmtu6,
    cfg.ipWantWake, cfg.ipIdent4Wake, cfg.ipGroups4Len, cfg.ipAcquiring4, cfg.ipReasmEarliest,
    by rw [hTcpHost6]; change sSync.tcp.host.rows = _; rw [hSyncTcp, hTcpEqC]; exact start.tcpRows,
    by rw [hTcpHost6]; change sSync.tcp.host.owed_len = _; rw [hSyncTcp, hTcpEqC]; exact start.tcpOwedLen,
    by rw [hTcpHost6]; change sSync.tcp.host.deferred_mask = _; rw [hSyncTcp, hTcpEqC]; exact start.tcpDeferredMask,
    by rw [hTcpHost6]; change sSync.tcp.host.prepared = _; rw [hSyncTcp, hTcpEqC]; exact start.tcpPrepared,
    by rw [hTcpHost6]; change sSync.tcp.host.reports_owed = _; rw [hSyncTcp, hTcpEqC]; exact start.tcpReportsOwed,
    hDue6, hIn6, hPend6, hCall6, hRep6, hRg6,
    hEnt6.trans hSyncEnt, hCnt6.trans hSyncCnt, hSet6.trans hSyncSet,
    hSE6, hDef6, hTurn6, ⟨qTxEmpty, hQEmptyLen, hRows6⟩,
    hPktLen, hUdpOutLen, hDrop20, hIpEnc, hIhl, hTot, hDf, hMf, hFrag, hTtl, hProto, hSrc, hDst,
    hOpts, hPay, hUdpEnc⟩

#print axioms borrowed_udp_loopback_poll1_egress

end StackGlue.Poll
