import StackProofs.Top.Glue.PollRoutedLoopbackPolled
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePollOps
import StackProofs.Top.Glue.PollBareIpLoopbackFirstPoll
import StackProofs.Top.Glue.PollBareIpLoopbackReceiveFinish
import StackProofs.Top.Glue.PollStandardOwnedSocketConstructor
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollNativeIpv4RouteOrderSpec

/-! # Routed bare-IP loopback: first poll and native next hops

The bare-IP loopback interface configured with two static IPv4 rows and the
default gateway `203.0.113.254` (`PollPublicRoutedNonemptyExampleSetup`),
with the standard owned socket set. The first actual `InterfaceOf.poll` at the
reached clock runs the slow socket synchronization, the empty receive, the
pull phase and the frame cycle. With routes installed, the lower drain runs
`Ip.prepare`, whose route branch calls `Host.set_now`: the poll moves the IP
clock to `callNow last_now`, leaves the rest of the interface, sends no frame
and answers `PollResult.None`. On the returned interface the native
`routes.lookup4` and `Host.next_hop4_for_at` pick, for the peer
`198.51.100.7`: the later `/25` row over the earlier `/24` row; between two
equal `/24` rows, the earlier one, in both orders; and for `198.51.101.7`,
outside both rows, the default gateway. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.StorageSliceVec
open StackEffect.Tx (ipMem linkMem ipPrepare prepare_ip_empty)

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

private abbrev udpMem := vecUdpMemory .Off
private abbrev udpSockMem := vecUdpSocketsMemory .Off
private abbrev UdpRow := fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
  (alloc.vec.Vec U8)
private abbrev metaRead := udpMem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev metaWrite := udpMem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev payRead := udpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev payWrite := udpMem.coreconvertAsMutSelf_PayloadSliceU8Inst

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem udp_reads_addresses (ad : UdpAddresses) :
    UdpEffect.ReadsAs udpMem.AddressListInst ad ⟨ad.v4.to_slice, ad.v6.to_slice, ad.any_ip⟩ := by
  refine ⟨rfl, rfl, ?_⟩
  change fictionet_layer_udp.memory.Addresses.Insts.Fictionet_layer_udpMemoryAddressList.any_ip
    (Array.Insts.CoreConvertAsRefSlice U32 4#usize)
    (Array.Insts.CoreConvertAsRefSlice U128 4#usize) ad = ok ad.any_ip
  unfold fictionet_layer_udp.memory.Addresses.Insts.Fictionet_layer_udpMemoryAddressList.any_ip
  rfl

private theorem unblock_cold_owned (ss : AppVecSockets)
    (tcpCold : ss.tcp.host.deferred_mask = 0#u8) (udpCold : ss.udp.udp.deferred_at = core.num.U64.MAX) :
    sockets.upper.SocketSet.unblocked_cold vecTcpSocketsMemory udpSockMem ss =
      ok { ss with tcp := { ss.tcp with due_at := 0#u64, input := true, touched := true } } := by
  unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
    sockets.udp.UdpSockets.unblock
  simp [tcpCold, udpCold]

/-- The slow socket synchronization on the routed loopback with the two empty
UDP rows of the standard owned socket set: the UDP source, sizes and checked
rows are installed, the TCP host takes the device MTU, and the generation is
copied with the bootstrap bit clear. -/
private theorem routed_sync_empty (ifc : iface.InterfaceOf R0 MB0) (ss : AppVecSockets)
    (hSources : ifc.stack.sources = (bareIpLoopbackCidr.address, 0#u128))
    (hSizes : ifc.stack.sizes = (1480#usize, 1460#usize))
    (hTcpDef : ss.tcp.host.deferred_mask = 0#u8)
    (hCfg : ss.config_gen = 0#u64)
    (hUdpErr : ss.udp.udp.send_error = none)
    (hUdpDef : ss.udp.udp.deferred_at = core.num.U64.MAX)
    (hUdpRows : ss.udp.udp.rows = loopbackUdpArenas.rows) :
    ∃ (udpSynced : sockets.udp.UdpSockets Unit (alloc.vec.Vec sockets.UdpEntry)
        (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8) (alloc.vec.Vec UdpRow) UdpAddresses)
      (gen : U64),
      iface.InterfaceOf.sync_sockets_slow vecTcpSocketsMemory udpSockMem ifc ss =
        ok { ss with
          tcp := { ss.tcp with
            host := { ss.tcp.host with device_mtu := ifc.cx.device_ip_mtu }
            due_at := 0#u64
            input := true
            touched := true },
          udp := udpSynced, config_gen := gen } ∧
      facade.aux_gen_set ifc.stack.config_gen false = ok gen ∧
      udpSynced.count = ss.udp.count ∧ udpSynced.udp.send_error = none ∧
      udpSynced.udp.source4 = bareIpLoopbackCidr.address ∧ udpSynced.udp.size4_max = 1480#usize ∧
      udpSynced.payload4_max = 1472#usize ∧
      ∃ a b : UdpRow, udpSynced.udp.rows.slice.val = [a, b] ∧ a.tx.len = 0#usize ∧ b.tx.len = 0#usize := by
  let ad := ifc.stack.addresses
  let u0 : AppVecUdpState :=
    { ss.udp.udp with source4 := bareIpLoopbackCidr.address, source6 := 0#u128, addresses := ad }
  let uSized : AppVecUdpState := { u0 with size4_max := 1480#usize, size6_max := 1460#usize }
  have hRowCount : udpMem.fictionet_corelayerRowsSelf_RowsSocketInst.count uSized.rows = ok 2#usize := by
    change (do let s ← ok uSized.rows.slice; ok s.len) = ok 2#usize
    rw [show uSized.rows = loopbackUdpArenas.rows from hUdpRows, Std.bind_ok]; rfl
  obtain ⟨x, hVal, hxAddr, hxTx⟩ : ∃ x : UdpRow,
      uSized.rows.slice.val = [x, x] ∧ x.address = none ∧ x.tx.len = 0#usize := by
    rw [show uSized.rows = loopbackUdpArenas.rows from hUdpRows]
    exact ⟨_, rfl, rfl, rfl⟩
  have hR0At : uSized.rows.slice.val[(0#usize : Usize).val]? = some x := by rw [hVal]; rfl
  have hR1At : uSized.rows.slice.val[(1#usize : Usize).val]? = some x := by rw [hVal]; rfl
  have hDropUnfit : fictionet_layer_udp.Udp.drop_unfit udpMem uSized = ok uSized := by
    unfold fictionet_layer_udp.Udp.drop_unfit
    refine thenOk hRowCount ?_
    have hRowAt : ∀ i (r : UdpRow), uSized.rows.slice.val[i.val]? = some r →
        udpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row uSized.rows i = ok (some r) := by
      intro i r hr
      change layer.Rows.Blanket.row (alloc.vec.Vec.Insts.CoreConvertAsRefSlice UdpRow)
        (alloc.vec.Vec.Insts.CoreConvertAsMutSlice UdpRow) uSized.rows i = _
      unfold layer.Rows.Blanket.row
      refine thenOk (a := uSized.rows.slice) rfl ?_
      unfold core.slice.Slice.get; rw [← hr]; rfl
    have hFront0 : fictionet_layer_udp.Queue.front metaRead metaWrite payRead payWrite x.tx = ok none := by
      unfold fictionet_layer_udp.Queue.front; simp [hxTx]
    have hFront1 : fictionet_layer_udp.Queue.front metaRead metaWrite payRead payWrite x.tx = ok none := by
      unfold fictionet_layer_udp.Queue.front; simp [hxTx]
    rw [fictionet_layer_udp.Udp.drop_unfit_loop]
    simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte, hRowAt 0#usize x hR0At,
      Std.bind_ok]
    cases x.wait_v6 <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, hFront0, Std.bind_ok,
        StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl]
      rw [fictionet_layer_udp.Udp.drop_unfit_loop]
      simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte, hRowAt 1#usize x hR1At,
        Std.bind_ok]
      cases x.wait_v6 <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, hFront1, Std.bind_ok,
          StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl]
        rw [fictionet_layer_udp.Udp.drop_unfit_loop]
        simp
  have hSetSizes : sockets.udp.UdpSockets.set_sizes udpSockMem { ss.udp with udp := u0 }
      1480#usize 1460#usize ifc.stack.last_now =
      ok { ss.udp with udp := uSized, payload4_max := 1472#usize, payload6_max := 1452#usize } := by
    unfold sockets.udp.UdpSockets.set_sizes
    refine thenOk (set_sizes_loop0_none udpSockMem { ss.udp with udp := u0 } ifc.stack.last_now hUdpErr) ?_
    have hUdpSizes : fictionet_layer_udp.Udp.set_sizes udpMem u0 1480#usize 1460#usize = ok uSized := by
      unfold fictionet_layer_udp.Udp.set_sizes
      have hNone : core.option.Option.is_none u0.send_error = true := by
        rw [show u0.send_error = none from hUdpErr]; rfl
      simp only [hNone, ↓reduceIte]
      exact hDropUnfit
    refine thenOk hUdpSizes ?_
    have hP4 : sockets.udp.payload_max 1480#usize fictionet_layer_udp.LENGTH4_MAX = ok 1472#usize := by
      have hNz : (1480#usize : Usize) ≠ 0#usize := by decide
      have hLt : (1480#usize : Usize) < fictionet_layer_udp.LENGTH4_MAX := by
        unfold fictionet_layer_udp.LENGTH4_MAX; decide
      simp only [sockets.udp.payload_max, hNz, hLt, ↓reduceIte, Std.bind_ok, ok.injEq]
      apply UScalar.eq_of_val_eq
      rw [CodecMeaning.usize_sat_sub_val, UdpLayerSend.header_val]; rfl
    have hP6 : sockets.udp.payload_max 1460#usize fictionet_layer_udp.LENGTH6_MAX = ok 1452#usize := by
      have hNz : (1460#usize : Usize) ≠ 0#usize := by decide
      have hLt : (1460#usize : Usize) < fictionet_layer_udp.LENGTH6_MAX := by
        unfold fictionet_layer_udp.LENGTH6_MAX; decide
      simp only [sockets.udp.payload_max, hNz, hLt, ↓reduceIte, Std.bind_ok, ok.injEq]
      apply UScalar.eq_of_val_eq
      rw [CodecMeaning.usize_sat_sub_val, UdpLayerSend.header_val]; rfl
    refine thenOk hP4 (thenOk hP6 ?_)
    exact thenOk (set_sizes_loop1_none udpSockMem uSized ifc.stack.last_now hUdpErr) rfl
  let x' : UdpRow := { x with address := none, checked4 := .Held, checked6 := .Unchecked }
  let rows1 := alloc.vec.Vec.mk (uSized.rows.slice.set_opt 0#usize (some x'))
  let rows2 := alloc.vec.Vec.mk (rows1.slice.set_opt 1#usize (some x'))
  have hSrc4Of : fictionet_layer_udp.source4_of udpMem.AddressListInst bareIpLoopbackCidr.address ad =
      ok bareIpLoopbackCidr.address := by
    rw [UdpEffect.source4_of_eq (udp_reads_addresses ad)]
    simp [UdpEffect.source4Of, show bareIpLoopbackCidr.address ≠ 0#u32 by unfold bareIpLoopbackCidr; decide]
  have hCheckSrc : fictionet_layer_udp.Udp.check_sources udpMem uSized =
      ok { uSized with rows := rows2 } := by
    unfold fictionet_layer_udp.Udp.check_sources
    refine thenOk hSrc4Of (thenOk hRowCount ?_)
    have hMut0 : udpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut uSized.rows 0#usize =
        ok (some x, fun item => alloc.vec.Vec.mk (uSized.rows.slice.set_opt 0#usize item)) := by
      change layer.Rows.Blanket.row_mut (alloc.vec.Vec.Insts.CoreConvertAsRefSlice UdpRow)
        (alloc.vec.Vec.Insts.CoreConvertAsMutSlice UdpRow) uSized.rows 0#usize = _
      unfold layer.Rows.Blanket.row_mut
      refine thenOk (a := (uSized.rows.slice, alloc.vec.Vec.mk)) rfl ?_
      have hGet : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice UdpRow)
          uSized.rows.slice 0#usize =
          ok (some x, fun item => uSized.rows.slice.set_opt 0#usize item) := by
        change ok (uSized.rows.slice.val[(0#usize).val]?, fun item => uSized.rows.slice.set_opt 0#usize item) = _
        rw [hR0At]
      exact thenOk hGet rfl
    have hR1At1 : rows1.slice.val[(1#usize).val]? = some x := by
      change (uSized.rows.slice.set_opt 0#usize (some x')).val[1]? = some x
      rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some]
      simpa using hR1At
    have hMut1 : udpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut rows1 1#usize =
        ok (some x, fun item => alloc.vec.Vec.mk (rows1.slice.set_opt 1#usize item)) := by
      change layer.Rows.Blanket.row_mut (alloc.vec.Vec.Insts.CoreConvertAsRefSlice UdpRow)
        (alloc.vec.Vec.Insts.CoreConvertAsMutSlice UdpRow) rows1 1#usize = _
      unfold layer.Rows.Blanket.row_mut
      refine thenOk (a := (rows1.slice, alloc.vec.Vec.mk)) rfl ?_
      have hGet : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice UdpRow)
          rows1.slice 1#usize =
          ok (some x, fun item => rows1.slice.set_opt 1#usize item) := by
        change ok (rows1.slice.val[(1#usize).val]?, fun item => rows1.slice.set_opt 1#usize item) = _
        rw [hR1At1]
      exact thenOk hGet rfl
    have hCheck0 := bare_ip_loopback_check_empty_send x ad hxAddr hxTx
    have hCheck1 := bare_ip_loopback_check_empty_send x ad hxAddr hxTx
    have hLoop : fictionet_layer_udp.Udp.check_sources_loop udpMem uSized.rows
        bareIpLoopbackCidr.address 0#u128 ad 2#usize 0#usize = ok rows2 := by
      rw [fictionet_layer_udp.Udp.check_sources_loop]
      simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte]
      refine thenOk hMut0 (thenOk (a := rows1) (thenOk hCheck0 rfl)
        (thenOk (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl) ?_))
      rw [fictionet_layer_udp.Udp.check_sources_loop]
      simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte]
      refine thenOk hMut1 (thenOk (a := rows2) (thenOk hCheck1 rfl)
        (thenOk (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl) ?_))
      rw [fictionet_layer_udp.Udp.check_sources_loop]
      simp
    rw [show uSized.addresses = ad from rfl, show uSized.source4 = bareIpLoopbackCidr.address from rfl,
      show uSized.source6 = 0#u128 from rfl]
    exact thenOk hLoop rfl
  have hRows2 : rows2.slice.val = [x', x'] := by
    change ((uSized.rows.slice.set_opt 0#usize (some x')).set_opt 1#usize (some x')).val = _
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some, Slice.set_opt_val_eq, CodecMeaning.set_opt_some]
    simp [hVal]
  let uChecked : AppVecUdpState := { uSized with rows := rows2 }
  let udpSynced := { ss.udp with udp := uChecked, payload4_max := 1472#usize, payload6_max := 1452#usize }
  obtain ⟨gen, genCall, _⟩ := has_aux_flag_aux_gen_set ifc.stack.config_gen false
  refine ⟨udpSynced, gen, ?_, genCall, rfl, hUdpErr, rfl, rfl, rfl, x', x', hRows2, hxTx, hxTx⟩
  unfold iface.InterfaceOf.sync_sockets_slow
  apply thenOk (show Stack.impl.sources ifc.stack = ok (bareIpLoopbackCidr.address, 0#u128) from
    congrArg ok hSources)
  apply thenOk (show Stack.impl.sizes ifc.stack = ok (1480#usize, 1460#usize) from congrArg ok hSizes)
  apply thenOk (a := ifc.stack.last_now) rfl
  apply thenOk (a := ad) rfl
  apply thenOk (a := ad) rfl
  apply thenOk hSetSizes
  apply thenOk hCheckSrc
  have tcpCall : fictionet_layer_tcp.Tcp.set_device_mtu
      vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host ifc.cx.device_ip_mtu =
      ok { ss.tcp.host with device_mtu := ifc.cx.device_ip_mtu } := rfl
  apply thenOk tcpCall
  have hBoot : sockets.upper.SocketSet.has_ipv4_bootstrap vecTcpSocketsMemory udpSockMem
      { ss with
        tcp := { ss.tcp with host := { ss.tcp.host with device_mtu := ifc.cx.device_ip_mtu } }
        udp := udpSynced } = ok false := by
    unfold sockets.upper.SocketSet.has_ipv4_bootstrap
    exact tcp_loopback_has_aux_flag_false_of_clear _ (by rw [hCfg]; decide)
  apply thenOk hBoot
  apply thenOk (a := ifc.stack.config_gen) rfl
  apply thenOk genCall
  exact unblock_cold_owned _ hTcpDef hUdpDef

/-- The frame cycle of the routed loopback's first poll: the drain moves the
IP clock, the TCP turn finds nothing, and the poll reports no change. -/
private theorem routed_finish (s : iface.InterfaceOf R0 MB0) (r0 r1 : routes.Route4)
    (ss : AppVecSockets) (stamp : time.Instant) (ready : RoutedLoopbackReady r0 r1 s.stack)
    (idle : OwnedTcpIdle ss.tcp.host) (due : ss.tcp.due_at = 0#u64) (input : ss.tcp.input = true)
    (pending : ss.tcp.pending = false) (room : ss.tcp.room_given = false)
    (called : ss.tcp.called = false) (reported : ss.tcp.reported = false) :
    iface.InterfaceOf.finish_frame_cycle true bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      s stamp ⟨[], none⟩ ss false true = ok (.None, routedPolled s, ⟨[], none⟩,
        { ss with tcp := { ss.tcp with
          now := s.stack.last_now
          input := false
          touched := false
          called := false
          reported := false } }) := by
  let polled := routedPolled s
  let clocked : AppVecSockets := { ss with tcp := { ss.tcp with now := polled.stack.last_now } }
  let tcpAfter := { clocked.tcp with input := false, touched := true }
  have dueAtClock : sockets.tcp.TcpSockets.egress_due vecTcpSocketsMemory clocked.tcp
      polled.stack.last_now = ok true := by
    simp [sockets.tcp.TcpSockets.egress_due, clocked, due]
  have idleStep : iface.egress.InterfaceOf.tcp_step true bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      polled stamp ⟨[], none⟩ clocked = ok (.Nothing, polled, ⟨[], none⟩, clocked) :=
    tcp_step_nothing_eq (driver := bareIpLoopbackDevice) (tcpMem := vecTcpSocketsMemory) (udpMem := udpSockMem)
      true polled clocked stamp ⟨[], none⟩ clocked.tcp.host (idle.prepare polled.stack.last_now)
  have tcpDone : sockets.tcp.TcpSockets.egress_done vecTcpSocketsMemory clocked.tcp false =
      ok tcpAfter := by
    simp [sockets.tcp.TcpSockets.egress_done, clocked, input, tcpAfter]
  have tcpTurn : iface.egress.InterfaceOf.tcp_turn true bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      polled stamp ⟨[], none⟩ clocked false false =
      ok (.Nothing, polled, ⟨[], none⟩, { clocked with tcp := tcpAfter }, false) := by
    unfold iface.egress.InterfaceOf.tcp_turn
    rw [iface.egress.InterfaceOf.tcp_turn_loop.eq_def]
    simp [idleStep, tcpDone]
  have chooseTcp : tx.Stack.tcp_first polled.stack = ok true := by
    simp [tx.Stack.tcp_first, polled, ready.turn]
  have turnRun : iface.egress.InterfaceOf.turn true bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      polled stamp ⟨[], none⟩ clocked (true, false) false =
      ok (.Nothing, polled, ⟨[], none⟩, { clocked with tcp := tcpAfter }, false) := by
    simp [iface.egress.InterfaceOf.turn, chooseTcp, tcpTurn]
  have readTime : Stack.impl.last_now polled.stack = ok polled.stack.last_now := rfl
  have scheduled : iface.egress.InterfaceOf.egress_until_blocked_loop true true false bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem polled stamp ⟨[], none⟩ ss false =
      ok (false, false, polled, ⟨[], none⟩, { ss with tcp := tcpAfter }) := by
    have exactTurn : iface.egress.InterfaceOf.turn true bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
        polled stamp ⟨[], none⟩ { ss with tcp := clocked.tcp, udp := ss.udp } (true, false) false =
        ok (.Nothing, polled, ⟨[], none⟩, { ss with tcp := tcpAfter }, false) := turnRun
    rw [iface.egress.InterfaceOf.egress_until_blocked_loop.eq_def]
    simp [readTime, dueAtClock, clocked, exactTurn]
  have drain := routed_loopback_lower_drain s r0 r1 ready stamp ⟨[], none⟩ false
  simp [iface.InterfaceOf.finish_frame_cycle, iface.egress.InterfaceOf.egress_loop,
    iface.egress.InterfaceOf.egress_for_queues, iface.egress.InterfaceOf.egress_until_blocked,
    drain, scheduled, tcpAfter, clocked, sockets.upper.SocketSet.finish_egress_poll,
    pending, room, called, reported, iface.poll_result_of, polled]

/-- Everything the routed loopback's builder, configure and first poll
return: the actual constructor, the standard owned socket set, the configure
commit and its readback, and the first poll's exact answer, interface and
synchronized sockets. -/
def RoutedFirstPoll (r0 r1 : routes.Route4) (sources : fictionet_layer_link.Sources)
    (ports : entropy.PortSource) (stamp : time.Instant) (id : U32) (tcpKey udpKey : Array U8 32#usize)
    (initialTcpMtu : U32) (fresh configured : iface.InterfaceOf R0 MB0) (ss out : AppVecSockets) : Prop :=
  iface.InterfaceOf.new R0 MB0 bareIpLoopbackDevice none sources ports ⟨[], none⟩ stamp =
    ok (some fresh, ⟨[], none⟩) ∧
  iface.InterfaceOf.configure fresh (routedLoopbackAddressing r0 r1) = ok (true, configured) ∧
  StandardOwnedSocketStart id tcpKey udpKey initialTcpMtu ss ∧
  configured.cx.addressing = routedLoopbackAddressing r0 r1 ∧ configured.cx.device_ip_mtu = 1500#u32 ∧
  configured.now = stamp ∧ configured.changed = false ∧ configured.stack.link.medium = .Ip ∧
  configured.stack.ip.host.v4_len = 1#usize ∧ configured.stack.ip.host.v4.val[0]? = some bareIpLoopbackCidr ∧
  configured.stack.ip.host.routes4_len = 2#usize ∧ configured.stack.ip.host.routes4.val.take 2 = [r0, r1] ∧
  configured.stack.ip.host.config.gateway4 = routedDefault4 ∧
  configured.stack.ip.host.redirect4_set = false ∧
  configured.stack.ip.host.last4 = (0#u32, none) ∧ configured.stack.ip.host.last4_until = core.num.U64.MAX ∧
  configured.stack.sources = (bareIpLoopbackCidr.address, 0#u128) ∧
  configured.stack.sizes = (1480#usize, 1460#usize) ∧
  (∃ raw : U64, configured.stack.config_gen = (raw ||| 1#u64) &&& ~~~9223372036854775808#u64) ∧
  iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
      configured stamp ⟨[], none⟩ ss =
    ok (.None, routedPolled configured, ⟨[], none⟩, out) ∧
  facade.aux_gen_set configured.stack.config_gen false = ok out.config_gen ∧
  out.tcp.host.device_mtu = 1500#u32 ∧ out.tcp.count = 0#usize ∧ out.udp.count = 0#usize ∧
  out.udp.udp.source4 = bareIpLoopbackCidr.address ∧ out.udp.udp.size4_max = 1480#usize ∧
  out.udp.payload4_max = 1472#usize

private theorem routed_first_poll_ready (r0 r1 : routes.Route4)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (stamp : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (initialTcpMtu : U32) :
    ∃ (fresh configured : iface.InterfaceOf R0 MB0) (ss out : AppVecSockets),
      RoutedFirstPoll r0 r1 sources ports stamp id tcpKey udpKey initialTcpMtu fresh configured ss out ∧
      RoutedLoopbackReady r0 r1 configured.stack := by
  obtain ⟨fresh, configured, make, configure, addressing, mtu, now, unchanged, ready⟩ :=
    routed_loopback_interface_configure r0 r1 sources ports stamp
  obtain ⟨ss, start⟩ := standard_owned_socket_constructor_at_mtu id tcpKey udpKey initialTcpMtu
  have start' := start
  obtain ⟨_, _, _, _, _, _, _, _, newSet, tcpCount, udpCount, _, _, _, _, udpRowsEq, _, _, _, idle⟩ := start'
  have fields := socket_set_new_fields newSet
  obtain ⟨udpSynced, gen, syncRun, genCall, syncedCount, syncedError, syncedSource, syncedSize,
      syncedPayload, a, b, syncedRows, emptyA, emptyB⟩ :=
    routed_sync_empty configured ss ready.sources ready.sizes idle.tcpDeferred idle.generation
      idle.udpError idle.udpDeferred (udpRowsEq.trans rfl)
  let synced : AppVecSockets := { ss with
    tcp := { ss.tcp with
      host := { ss.tcp.host with device_mtu := configured.cx.device_ip_mtu }
      due_at := 0#u64
      input := true
      touched := true },
    udp := udpSynced, config_gen := gen }
  have pollRun := bare_ip_loopback_first_poll configured ss synced stamp now unchanged ready.medium
    idle.generation ready.generation syncRun
  have pulled := bare_ip_loopback_pull_after_receive configured synced a b syncedRows emptyA emptyB
    syncedError idle.tcpReports ready.noNotices ready.linkLater ready.sixCurrent
  have syncedIdle : OwnedTcpIdle synced.tcp.host :=
    ⟨idle.tcpIdle.row, idle.tcpIdle.count, idle.tcpIdle.owed, idle.tcpIdle.deferred, idle.tcpIdle.prepared⟩
  have finish := routed_finish configured r0 r1 { synced with udp_quiet := true } stamp ready syncedIdle
    rfl rfl idle.tcpFacade.1 idle.tcpFacade.2 fields.tcpCalled fields.tcpReported
  let out : AppVecSockets := { synced with
    udp_quiet := true
    tcp := { synced.tcp with
      now := configured.stack.last_now
      input := false
      touched := false
      called := false
      reported := false } }
  refine ⟨fresh, configured, ss, out, ⟨make, configure, start, addressing, mtu, now, unchanged, ready.medium,
    ready.v4Len, ready.v4Head, ready.routes4Len, ready.routes4, by rw [ready.config], ready.noRedirect,
    ready.last4, ready.last4Until, ready.sources, ready.sizes, ready.generation, ?_, genCall, mtu,
    tcpCount, syncedCount.trans udpCount, syncedSource, syncedSize, syncedPayload⟩, ready⟩
  rw [pollRun]
  simp only [pulled, Std.bind_ok, Std.uncurry_apply_pair]
  exact finish

/-- The routed loopback's actual builder, configure and first poll, for any
two installed IPv4 rows. -/
theorem routed_loopback_builder_first_poll (r0 r1 : routes.Route4)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (stamp : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (initialTcpMtu : U32) :
    ∃ (fresh configured : iface.InterfaceOf R0 MB0) (ss out : AppVecSockets),
      RoutedFirstPoll r0 r1 sources ports stamp id tcpKey udpKey initialTcpMtu fresh configured ss out := by
  obtain ⟨fresh, configured, ss, out, run, _⟩ :=
    routed_first_poll_ready r0 r1 sources ports stamp id tcpKey udpKey initialTcpMtu
  exact ⟨fresh, configured, ss, out, run⟩

#print axioms routed_loopback_builder_first_poll

section Hops

open IpLayerWire IpLayerHost FictionetSpec.Ip FictionetSpec.Ip.Host

private theorem routed_example (r0 r1 : routes.Route4) (hop : U32) (nonzero : hop ≠ 0#u32)
    (which0 : r0 = routedRowWide ∨ r0 = routedRowNarrow ∨ r0 = routedRowTwin)
    (which1 : r1 = routedRowWide ∨ r1 = routedRowNarrow ∨ r1 = routedRowTwin)
    (order : ∀ now : Nat, now < 18446744073709551615 →
      OrderedRoute4Match [r0, r1] routedPeer4.bv now (some hop))
    (chosen : hop4WithStatic routedHopConfig [bareIpLoopbackCidr] none (some hop) bareIpLoopbackCidr.address
      routedPeer4 0#u8 = some hop)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (stamp : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (initialTcpMtu : U32) :
    ∃ (fresh configured : iface.InterfaceOf R0 MB0) (ss out : AppVecSockets),
      RoutedFirstPoll r0 r1 sources ports stamp id tcpKey udpKey initialTcpMtu fresh configured ss out ∧
      RoutedHops [r0, r1] hop (routedPolled configured).stack.ip.host := by
  obtain ⟨fresh, configured, ss, out, run, ready⟩ :=
    routed_first_poll_ready r0 r1 sources ports stamp id tcpKey udpKey initialTcpMtu
  have early := routed_loopback_now_lt configured
  obtain ⟨peerLookup, peerNext⟩ := routed_loopback_next_hop r0 r1 configured ready routedPeer4 _ (order _ early)
  obtain ⟨_, offNext⟩ := routed_loopback_next_hop r0 r1 configured ready routedOffTable4 _
    (routed_off_table r0 r1 _ which0 which1)
  refine ⟨fresh, configured, ss, out, run, order _ early, peerLookup, ?_, ?_, nonzero⟩
  · rw [peerNext, chosen]
  · rw [offNext, routed_default_hop]

end Hops

/-- Overlapping rows `[198.51.100.0/24 via 203.0.113.1, 198.51.100.0/25 via
203.0.113.2]`: after the actual builder, configure and first poll, the native
lookup and next hop for `198.51.100.7` take the later `/25` row. -/
theorem routed_loopback_overlap_example
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (stamp : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (initialTcpMtu : U32) :
    ∃ (fresh configured : iface.InterfaceOf R0 MB0) (ss out : AppVecSockets),
      RoutedFirstPoll routedRowWide routedRowNarrow sources ports stamp id tcpKey udpKey initialTcpMtu
        fresh configured ss out ∧
      RoutedHops [routedRowWide, routedRowNarrow] routedHopNarrow (routedPolled configured).stack.ip.host :=
  routed_example _ _ _ (by decide) (Or.inl rfl) (Or.inr (Or.inl rfl)) routed_overlap_order
    (routed_static_hop _ (Or.inr (Or.inl rfl))) sources ports stamp id tcpKey udpKey initialTcpMtu

/-- Equal-prefix rows `[198.51.100.0/24 via 203.0.113.1, 198.51.100.0/24 via
203.0.113.3]`: the earlier row wins. -/
theorem routed_loopback_tie_example
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (stamp : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (initialTcpMtu : U32) :
    ∃ (fresh configured : iface.InterfaceOf R0 MB0) (ss out : AppVecSockets),
      RoutedFirstPoll routedRowWide routedRowTwin sources ports stamp id tcpKey udpKey initialTcpMtu
        fresh configured ss out ∧
      RoutedHops [routedRowWide, routedRowTwin] routedHopWide (routedPolled configured).stack.ip.host :=
  routed_example _ _ _ (by decide) (Or.inl rfl) (Or.inr (Or.inr rfl)) routed_tie_order
    (routed_static_hop _ (Or.inl rfl)) sources ports stamp id tcpKey udpKey initialTcpMtu

/-- The same equal-prefix rows in the reverse order: the earlier row, now
`203.0.113.3`, wins. -/
theorem routed_loopback_tie_reversed_example
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (stamp : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (initialTcpMtu : U32) :
    ∃ (fresh configured : iface.InterfaceOf R0 MB0) (ss out : AppVecSockets),
      RoutedFirstPoll routedRowTwin routedRowWide sources ports stamp id tcpKey udpKey initialTcpMtu
        fresh configured ss out ∧
      RoutedHops [routedRowTwin, routedRowWide] routedHopTwin (routedPolled configured).stack.ip.host :=
  routed_example _ _ _ (by decide) (Or.inr (Or.inr rfl)) (Or.inl rfl) routed_tie_reversed_order
    (routed_static_hop _ (Or.inr (Or.inr rfl))) sources ports stamp id tcpKey udpKey initialTcpMtu

#print axioms routed_loopback_overlap_example
#print axioms routed_loopback_tie_example
#print axioms routed_loopback_tie_reversed_example

end StackGlue.Poll
