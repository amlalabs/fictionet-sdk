import StackProofs.Top.Glue.PollPublicRoutedNonemptyExampleSetup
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

/-- The routed loopback interface after its first poll: the IP clock is at
`callNow last_now` and nothing else has moved. -/
abbrev routedPolled (s : iface.InterfaceOf R0 MB0) : iface.InterfaceOf R0 MB0 :=
  { s with stack := { s.stack with ip := { s.stack.ip with
    host := { s.stack.ip.host with now := Machines.callNow s.stack.last_now } } } }

private theorem u64_max_val : core.num.U64.MAX.val = U64.max := by
  simp [U64.max, U64.numBits]; rfl

private theorem call_now_idem (t : U64) :
    Machines.callNow (Machines.callNow t) = Machines.callNow t := by
  apply UScalar.eq_of_val_eq
  simp only [Machines.callNow_val]
  omega

private theorem call_now_below (t : U64) : ¬ (Machines.callNow t ≥ core.num.U64.MAX) := by
  intro ge
  have v : core.num.U64.MAX.val ≤ (Machines.callNow t).val := ge
  rw [Machines.callNow_val, u64_max_val] at v
  have : 0 < U64.max := by simp [U64.max, U64.numBits]
  omega

/-- With both route caches unbounded, `Host.set_now` moves only the clock. -/
private theorem routed_set_now (h : StackHost R0 MB0) (t : U64)
    (until4 : h.last4_until = core.num.U64.MAX) (until6 : h.last6_until = core.num.U64.MAX) :
    Host.set_now (ipMem R0 MB0) h (Machines.callNow t) = ok { h with now := Machines.callNow t } := by
  have c4 : ¬ (Machines.callNow t ≥ h.last4_until) := by rw [until4]; exact call_now_below t
  have c6 : ¬ (Machines.callNow t ≥ h.last6_until) := by rw [until6]; exact call_now_below t
  unfold Host.set_now
  rw [Machines.call_time_eq, call_now_idem, Std.bind_ok]
  simp only [c4, c6, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair]

/-- On the routed loopback, the native `Ip.prepare` takes the installed-route
branch, sets the host clock and has nothing to send. -/
private theorem routed_ip_prepare (st : Stack R0 MB0) (r0 r1 : routes.Route4)
    (ready : RoutedLoopbackReady r0 r1 st) :
    ipPrepare R0 MB0 st.ip st.last_now =
      ok (none, { st.ip with host := { st.ip.host with now := Machines.callNow st.last_now } }) := by
  let now := Machines.callNow st.last_now
  let h' : StackHost R0 MB0 := { st.ip.host with now := now }
  have want :
      (if st.ip.host.want_wake != core.num.U64.MAX then do
        let eff ← if now > st.ip.host.now then ok now else ok st.ip.host.now
        if st.ip.host.want_wake = 0#u64 then
          let limit ← core.num.U64.MAX - 1#u64
          if eff < limit then eff + 1#u64 else ok limit
        else if st.ip.host.want_wake ≤ eff then ok core.num.U64.MAX else ok st.ip.host.want_wake
      else ok st.ip.host.want_wake) = ok st.ip.host.want_wake := by
    simp [ready.resolution]
  have routesOn : ((st.ip.host.routes4_len ||| st.ip.host.routes6_len) != 0#usize) = true := by
    rw [ready.routes4Len, ready.routes6Len]; decide
  have routes :
      (if (st.ip.host.routes4_len ||| st.ip.host.routes6_len) != 0#usize then
        Host.set_now (ipMem R0 MB0) st.ip.host now else ok st.ip.host) = ok h' := by
    simp only [routesOn, ↓reduceIte]
    exact routed_set_now st.ip.host st.last_now ready.last4Until ready.last6Until
  have ident : (st.ip.host.ident4_wake != 0#u64) = false := by simp [ready.identRetry]
  have icmpOff : (st.ip.host.icmp.len != 0#usize) = false := by simp [ready.icmpEmpty]
  have reasmOff : (st.ip.reasm.earliest != core.num.U64.MAX) = false := by simp [ready.reassembly]
  have front : icmp.Icmp.front (ipMem R0 MB0) h'.icmp = ok none := by
    unfold icmp.Icmp.front
    simp [h', ready.icmpEmpty]
  unfold ipPrepare Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
  rw [Machines.call_time_eq, Std.bind_ok, want, Std.bind_ok]
  simp only [lift, bind_ok]
  rw [routes, Std.bind_ok]
  simp only [h', ident, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
  have n4 := ready.noPmtu4
  have n6 := ready.noPmtu6
  simp (disch := simp only [n4, n6]) only [IpLayerPmtu.path_mtu_clock_idle, Std.bind_ok, bind_ok]
  simp only [icmpOff, reasmOff, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  rw [front]
  simp only [Std.bind_ok]
  rfl

/-- The lower drain of the routed loopback's first poll: one native step that
prepares IP, sets its clock and sends nothing. -/
private theorem routed_lower_drain (s : iface.InterfaceOf R0 MB0) (r0 r1 : routes.Route4)
    (ready : RoutedLoopbackReady r0 r1 s.stack) (stamp : time.Instant)
    (dev : BareIpLoopbackState) (changed : Bool) :
    iface.egress.InterfaceOf.lower_drain bareIpLoopbackDevice s stamp dev changed =
      ok (true, routedPolled s, dev, changed) := by
  have linkRead : tx.Stack.needs_link_drain s.stack = ok false := by
    unfold tx.Stack.needs_link_drain
    simp [ready.linkOwed, not_le_of_gt ready.linkLater]
  have advanced : fictionet_layer_link.Link.advance linkMem s.stack.link s.stack.last_now = ok s.stack.link := by
    rw [LinkEffect.advance_eq]
    have clock : LinkEffect.advancedNow s.stack.link.now s.stack.last_now = s.stack.link.now := by
      simp [LinkEffect.advancedNow, not_lt_of_ge ready.linkClock]
    have unchanged : LinkEffect.advancedLink s.stack.link s.stack.last_now = s.stack.link := by
      unfold LinkEffect.advancedLink
      rw [clock]
    rw [unchanged]
  have retry : Host.identification_retry_due (ipMem R0 MB0) s.stack.ip.host s.stack.last_now = ok false := by
    unfold Host.identification_retry_due
    simp [ready.identRetry]
  have ipRead : tx.Stack.needs_ip_drain s.stack = ok true := by
    unfold tx.Stack.needs_ip_drain
    have combine : (((0#usize : Usize) ||| 2#usize) ||| 0#usize) = 2#usize := by decide
    have twoOn : ((2#usize : Usize) != 0#usize) = true := by decide
    have wake : reasm.Reassembly.wake (ipMem R0 MB0) s.stack.ip.reasm = ok s.stack.ip.reasm.earliest := rfl
    simp [wake, retry, ready.icmpEmpty, ready.routes4Len, ready.routes6Len, combine, twoOn, lift]
  have ipStep : tx.Stack.prepare_ip s.stack = ok (none, (routedPolled s).stack) :=
    prepare_ip_empty s.stack _ (routed_ip_prepare s.stack r0 r1 ready)
  have lower : tx.Stack.prepare_lower s.stack = ok (none, (routedPolled s).stack) := by
    unfold tx.Stack.prepare_lower
    simp only [linkRead, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, advanced, ipRead,
      tx.Stack.prepare_lower_ip, ipStep, Std.uncurry_apply_pair]
  have step : iface.egress.InterfaceOf.lower_step bareIpLoopbackDevice s.stack stamp dev =
      ok (.Nothing, (routedPolled s).stack, dev) := by
    simp only [iface.egress.InterfaceOf.lower_step, lower, Std.bind_ok, Std.uncurry_apply_pair]
  exact lower_drain_of_run (ifaceState := s) (LowerDrain.idle (changed := changed) step)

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
  have drain := routed_lower_drain s r0 r1 ready stamp ⟨[], none⟩ false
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

/-- The native hop readback on a polled host: the ordered table match, the
native `routes.lookup4` result and `Host.next_hop4_for_at` for the peer and for
the off-table probe. -/
def RoutedHops (rows : List routes.Route4) (hop : U32) (host : StackHost R0 MB0) : Prop :=
  OrderedRoute4Match rows routedPeer4.bv host.now.val (some hop) ∧
  routes.lookup4 host.routes4.to_slice host.routes4_len routedPeer4 host.now = ok (some hop) ∧
  Host.next_hop4_for_at (ipMem R0 MB0) host bareIpLoopbackCidr.address routedPeer4 0#u8 host.now =
    ok (some hop) ∧
  Host.next_hop4_for_at (ipMem R0 MB0) host bareIpLoopbackCidr.address routedOffTable4 0#u8 host.now =
    ok (some routedDefault4) ∧
  hop ≠ 0#u32

#print axioms routed_loopback_builder_first_poll

section Hops

open IpLayerWire IpLayerHost FictionetSpec.Ip FictionetSpec.Ip.Host

private theorem routed_now_lt (s : iface.InterfaceOf R0 MB0) :
    (routedPolled s).stack.ip.host.now.val < 18446744073709551615 := by
  show (Machines.callNow s.stack.last_now).val < _
  rw [Machines.callNow_val]
  have : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  omega

/-- On the polled routed host, the native table scan returns the ordered
match of the two installed rows, and the native next hop is the selection
rule applied to the loopback address, the default gateway and that match. -/
private theorem routed_next_hop (r0 r1 : routes.Route4) (s : iface.InterfaceOf R0 MB0)
    (ready : RoutedLoopbackReady r0 r1 s.stack) (dst : U32) (sel : Option U32)
    (ordered : OrderedRoute4Match [r0, r1] dst.bv (routedPolled s).stack.ip.host.now.val sel) :
    routes.lookup4 (routedPolled s).stack.ip.host.routes4.to_slice (routedPolled s).stack.ip.host.routes4_len
        dst (routedPolled s).stack.ip.host.now = ok sel ∧
    Host.next_hop4_for_at (ipMem R0 MB0) (routedPolled s).stack.ip.host bareIpLoopbackCidr.address dst 0#u8
        (routedPolled s).stack.ip.host.now =
      ok (hop4WithStatic routedHopConfig [bareIpLoopbackCidr] none sel bareIpLoopbackCidr.address dst 0#u8) := by
  have table : (routedPolled s).stack.ip.host.routes4.to_slice.val.take
      (routedPolled s).stack.ip.host.routes4_len.val = [r0, r1] := by
    simp only [Array.val_to_slice, ready.routes4Len]
    exact ready.routes4
  have lookup := lookup4_eq_of_orderedRoute4Match _ _ dst _ (by rw [table]; exact ordered)
  obtain ⟨sel', run, _, spec⟩ := next_hop4_for_at_static_lookup_spec (ipMem R0 MB0)
    (routedPolled s).stack.ip.host (routedPolled s).stack.ip.host.v4.to_slice
    (routedPolled s).stack.ip.host.routes4.to_slice rfl (by simp [ready.v4Len]) rfl
    bareIpLoopbackCidr.address dst 0#u8 (routedPolled s).stack.ip.host.now
  obtain rfl : sel' = sel := Library.ok_inj (run.symm.trans lookup)
  obtain ⟨hop, hopRun, hopEq⟩ := Library.ok_of_spec spec
  have addrs : (routedPolled s).stack.ip.host.v4.to_slice.val.take (routedPolled s).stack.ip.host.v4_len.val =
      [bareIpLoopbackCidr] := by
    have head := ready.v4Head
    simp only [Array.val_to_slice, ready.v4Len]
    generalize s.stack.ip.host.v4.val = l at head ⊢
    cases l with
    | nil => cases head
    | cons c rest =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at head
      subst head
      simp
  have redir : redirOf (routedPolled s).stack.ip.host = none := by simp [redirOf, ready.noRedirect]
  have config : (routedPolled s).stack.ip.host.config = routedHopConfig := ready.config
  refine ⟨lookup, ?_⟩
  rw [hopRun, hopEq, addrs, redir, config]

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
  have early := routed_now_lt configured
  obtain ⟨peerLookup, peerNext⟩ := routed_next_hop r0 r1 configured ready routedPeer4 _ (order _ early)
  obtain ⟨_, offNext⟩ := routed_next_hop r0 r1 configured ready routedOffTable4 _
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
