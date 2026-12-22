import StackProofs.Top.Glue.PollRoutedLoopbackPolled
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePollOps
import StackProofs.Top.Glue.PollBareIpLoopbackReceiveFinish
import StackProofs.Top.Glue.PollStandardOwnedSocketConstructor
import StackProofs.Top.Glue.PollInitialSockets

/-! # Routed bare-IP loopback: socket synchronization and frame cycle

The slow socket synchronization of the routed loopback on a socket set whose
two UDP rows are equal, unbound and empty, and the frame cycle that follows:
the lower drain moves the IP clock, the idle TCP turn finds nothing and the
poll reports no change. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private abbrev udpMem := vecUdpMemory .Off
private abbrev udpSockMem := vecUdpSocketsMemory .Off
/-- A UDP row of the standard owned socket set. -/
abbrev RoutedUdpRow := fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
  (alloc.vec.Vec U8)
private abbrev metaRead := udpMem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev metaWrite := udpMem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev payRead := udpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev payWrite := udpMem.coreconvertAsMutSelf_PayloadSliceU8Inst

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

/-- A UDP row after the source check of the routed loopback's synchronization:
unbound, IPv4 source held, IPv6 source unchecked. -/
def routedCheckedRow (x : RoutedUdpRow) : RoutedUdpRow := { x with address := none, checked4 := .Held, checked6 := .Unchecked }

/-- The slow socket synchronization on the routed loopback with two equal
unbound, empty UDP rows: the UDP source, addresses, sizes and checked rows are
installed, the TCP host takes the device MTU, and the generation is copied
with the bootstrap bit clear. -/
theorem routed_sync_rows (ifc : iface.InterfaceOf R0 MB0) (ss : AppVecSockets) (x : RoutedUdpRow)
    (hSources : ifc.stack.sources = (bareIpLoopbackCidr.address, 0#u128))
    (hSizes : ifc.stack.sizes = (1480#usize, 1460#usize))
    (hTcpDef : ss.tcp.host.deferred_mask = 0#u8)
    (hClear : (ss.config_gen &&& 9223372036854775808#u64) = 0#u64)
    (hUdpErr : ss.udp.udp.send_error = none)
    (hUdpDef : ss.udp.udp.deferred_at = core.num.U64.MAX)
    (hRows : ss.udp.udp.rows.slice.val = [x, x]) (hxAddr : x.address = none) (hxTx : x.tx.len = 0#usize) :
    ∃ (rows : alloc.vec.Vec RoutedUdpRow) (gen : U64),
      iface.InterfaceOf.sync_sockets_slow vecTcpSocketsMemory udpSockMem ifc ss =
        ok { ss with
          tcp := { ss.tcp with
            host := { ss.tcp.host with device_mtu := ifc.cx.device_ip_mtu }
            due_at := 0#u64
            input := true
            touched := true },
          udp := { ss.udp with
            udp := { ss.udp.udp with
              source4 := bareIpLoopbackCidr.address
              source6 := 0#u128
              addresses := ifc.stack.addresses
              size4_max := 1480#usize
              size6_max := 1460#usize
              rows }
            payload4_max := 1472#usize
            payload6_max := 1452#usize },
          config_gen := gen } ∧
      facade.aux_gen_set ifc.stack.config_gen false = ok gen ∧
      rows.slice.val = [routedCheckedRow x, routedCheckedRow x] := by
  let ad := ifc.stack.addresses
  let u0 : AppVecUdpState :=
    { ss.udp.udp with source4 := bareIpLoopbackCidr.address, source6 := 0#u128, addresses := ad }
  let uSized : AppVecUdpState := { u0 with size4_max := 1480#usize, size6_max := 1460#usize }
  have hRowCount : udpMem.fictionet_corelayerRowsSelf_RowsSocketInst.count uSized.rows = ok 2#usize := by
    change (do let s ← ok uSized.rows.slice; ok s.len) = ok 2#usize
    rw [Std.bind_ok]
    congr 1
    apply UScalar.eq_of_val_eq
    change ss.udp.udp.rows.slice.val.length = 2
    rw [hRows]
    rfl
  have hVal : uSized.rows.slice.val = [x, x] := hRows
  have hR0At : uSized.rows.slice.val[(0#usize : Usize).val]? = some x := by rw [hVal]; rfl
  have hR1At : uSized.rows.slice.val[(1#usize : Usize).val]? = some x := by rw [hVal]; rfl
  have hDropUnfit : fictionet_layer_udp.Udp.drop_unfit udpMem uSized = ok uSized := by
    unfold fictionet_layer_udp.Udp.drop_unfit
    refine thenOk hRowCount ?_
    have hRowAt : ∀ i (r : RoutedUdpRow), uSized.rows.slice.val[i.val]? = some r →
        udpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row uSized.rows i = ok (some r) := by
      intro i r hr
      change layer.Rows.Blanket.row (alloc.vec.Vec.Insts.CoreConvertAsRefSlice RoutedUdpRow)
        (alloc.vec.Vec.Insts.CoreConvertAsMutSlice RoutedUdpRow) uSized.rows i = _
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
    exact thenOk (set_sizes_loop1_none udpSockMem
      { ss.udp with udp := uSized, payload4_max := 1472#usize, payload6_max := 1452#usize } ifc.stack.last_now hUdpErr) rfl
  let x' : RoutedUdpRow := { x with address := none, checked4 := .Held, checked6 := .Unchecked }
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
      change layer.Rows.Blanket.row_mut (alloc.vec.Vec.Insts.CoreConvertAsRefSlice RoutedUdpRow)
        (alloc.vec.Vec.Insts.CoreConvertAsMutSlice RoutedUdpRow) uSized.rows 0#usize = _
      unfold layer.Rows.Blanket.row_mut
      refine thenOk (a := (uSized.rows.slice, alloc.vec.Vec.mk)) rfl ?_
      have hGet : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice RoutedUdpRow)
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
      change layer.Rows.Blanket.row_mut (alloc.vec.Vec.Insts.CoreConvertAsRefSlice RoutedUdpRow)
        (alloc.vec.Vec.Insts.CoreConvertAsMutSlice RoutedUdpRow) rows1 1#usize = _
      unfold layer.Rows.Blanket.row_mut
      refine thenOk (a := (rows1.slice, alloc.vec.Vec.mk)) rfl ?_
      have hGet : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice RoutedUdpRow)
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
  refine ⟨rows2, gen, ?_, genCall, hRows2⟩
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
    exact tcp_loopback_has_aux_flag_false_of_clear _ hClear
  apply thenOk hBoot
  apply thenOk (a := ifc.stack.config_gen) rfl
  apply thenOk genCall
  exact unblock_cold_owned _ hTcpDef hUdpDef

/-- The frame cycle of the routed loopback's first poll: the drain moves the
IP clock, the TCP turn finds nothing, and the poll reports a change only if an
arrival or a failed lookup marked the sockets before it. -/
theorem routed_finish (s : iface.InterfaceOf R0 MB0) (r0 r1 : routes.Route4)
    (ss : AppVecSockets) (stamp : time.Instant) (ready : RoutedLoopbackReady r0 r1 s.stack)
    (idle : OwnedTcpIdle ss.tcp.host) (due : ss.tcp.due_at = 0#u64) (input : ss.tcp.input = true)
    (pending : ss.tcp.pending = false) (room : ss.tcp.room_given = false)
    (called : ss.tcp.called = false) (reported : ss.tcp.reported = false) :
    iface.InterfaceOf.finish_frame_cycle true bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      s stamp ⟨[], none⟩ ss false true =
        ok (if ss.arrived_changed then .SocketStateChanged else .None, routedPolled s, ⟨[], none⟩,
          { ss with
            tcp := { ss.tcp with
              now := s.stack.last_now
              input := false
              touched := false
              called := false
              reported := false }
            arrived_changed := false }) := by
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
  split <;> simp_all

end StackGlue.Poll
