import StackProofs.Top.Glue.PollBareIpLoopbackUdpSizes
import StackProofs.Top.Glue.PollReceivePrepBootstrap

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev mem := vecUdpMemory .Off
private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev metaRead := mem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev metaWrite := mem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev payloadRead := mem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev payloadWrite := mem.coreconvertAsMutSelf_PayloadSliceU8Inst

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private def seededSockets {R MB : Usize} (s : iface.InterfaceOf R MB) (ss : AppVecSockets) :
    AppVecSockets :=
  { ss with udp := { ss.udp with udp := { ss.udp.udp with
    source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := s.stack.addresses } } }

private def sizedSockets (ss : AppVecSockets) : AppVecSockets :=
  { ss with udp := { ss.udp with
    udp := { ss.udp.udp with size4_max := 1480#usize, size6_max := 1460#usize }
    payload4_max := 1472#usize
    payload6_max := 1452#usize } }

private theorem unblock_cold_owned (ss : AppVecSockets)
    (tcpCold : ss.tcp.host.deferred_mask = 0#u8) (udpCold : ss.udp.udp.deferred_at = core.num.U64.MAX) :
    sockets.upper.SocketSet.unblocked_cold vecTcpSocketsMemory udpMemory ss =
      ok { ss with tcp := { ss.tcp with due_at := 0#u64, input := true, touched := true } } := by
  unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
    sockets.udp.UdpSockets.unblock
  simp [tcpCold, udpCold]

/-- The complete slow socket synchronization on the bare-IP fixture installs
the IPv4 source and both sizes, preserves the queued datagram, and marks the
UDP source held. The two transports start without deferred transmissions. -/
theorem bare_ip_loopback_sync_sockets_slow {R MB : Usize} (s : iface.InterfaceOf R MB) (ss : AppVecSockets)
    (rowA rowB : Row) (m : Meta) (met : Slice Meta) (pay : Slice U8)
    (sources : s.stack.sources = (bareIpLoopbackCidr.address, 0#u128))
    (sizes : s.stack.sizes = (1480#usize, 1460#usize))
    (rows : ss.udp.udp.rows.slice.val = [rowA, rowB])
    (noError : ss.udp.udp.send_error = none)
    (tcpCold : ss.tcp.host.deferred_mask = 0#u8)
    (udpCold : ss.udp.udp.deferred_at = core.num.U64.MAX)
    (bootOff : facade.has_aux_flag ss.config_gen = ok false)
    (wildA : rowA.address = none) (wildB : rowB.address = none)
    (emptyB : rowB.tx.len = 0#usize)
    (view : UdpQueue.View metaRead payloadRead rowA.tx [m] met pay)
    (port : U16) (tos : U8) (hopLimit : Option U8) (df : fictionet_interface_datagrams.DfMode)
    (entry : m.entry = .Outbound port .Unchecked tos hopLimit df)
    (localAddr : m.local = .V4 (Array.repeat 4#usize 0#u8))
    (ip : Array U8 4#usize) (remote : m.remote = .V4 ip) (length : m.len.val ≤ 1472) :
    ∃ (out : AppVecSockets) (rowA' rowB' : Row) (met' : Slice Meta),
      iface.InterfaceOf.sync_sockets_slow vecTcpSocketsMemory udpMemory s ss = ok out ∧
      out.udp.udp.rows.slice.val = [rowA', rowB'] ∧
      out.udp.udp.source4 = bareIpLoopbackCidr.address ∧
      out.udp.payload4_max = 1472#usize ∧ out.udp.payload6_max = 1452#usize ∧
      out.udp.entries = ss.udp.entries ∧
      rowA'.checked4 = .Held ∧ rowB'.checked4 = .Held ∧
      rowA'.rx = rowA.rx ∧ rowB'.rx = rowB.rx ∧ rowB'.tx = rowB.tx ∧
      rowA'.tx.payload = rowA.tx.payload ∧
      (UdpQueue.View metaRead payloadRead rowA'.tx
        [{ m with entry := .Outbound port .Held tos hopLimit df }] met' pay) ∧
      rowA' = { rowA with address := none, checked4 := .Held, checked6 := .Unchecked, tx := rowA'.tx } ∧
      rowB' = { rowB with address := none, checked4 := .Held, checked6 := .Unchecked } ∧
      out.udp.udp = { ss.udp.udp with
        rows := out.udp.udp.rows
        source4 := bareIpLoopbackCidr.address
        source6 := 0#u128
        addresses := s.stack.addresses
        size4_max := 1480#usize
        size6_max := 1460#usize } ∧
      facade.has_aux_flag out.config_gen = ok false ∧
      facade.aux_gen_set s.stack.config_gen false = ok out.config_gen ∧
      out.tcp.host.reports_owed = ss.tcp.host.reports_owed ∧ out.udp.count = ss.udp.count ∧
      out.tcp = { ss.tcp with
        host := { ss.tcp.host with device_mtu := s.cx.device_ip_mtu }
        due_at := 0#u64
        input := true
        touched := true } := by
  let seed := seededSockets s ss
  let sized := sizedSockets seed
  have sizeCall : sockets.udp.UdpSockets.set_sizes udpMemory seed.udp
      1480#usize 1460#usize s.stack.last_now = ok sized.udp :=
    bare_ip_loopback_udp_set_sizes seed rowA rowB m ip s.stack.last_now rows noError
      (UdpQueue.front_view metaRead metaWrite payloadRead payloadWrite view) emptyB remote length
  have source4 : sized.udp.udp.source4 = bareIpLoopbackCidr.address := congrArg Prod.fst sources
  have source6 : sized.udp.udp.source6 = 0#u128 := congrArg Prod.snd sources
  obtain ⟨u, a', b', met', checked, checkedRows, usedSource, flagA, flagB, rxA, rxB, txB, bytes,
      queued, deferred, udpFrame, frameA, frameB⟩ :=
    bare_ip_loopback_udp_check_sources sized rowA rowB m met pay rows source4 source6 wildA wildB
      emptyB view port tos hopLimit df entry localAddr ip remote
  obtain ⟨gen, genCall, auxFlag⟩ := has_aux_flag_aux_gen_set s.stack.config_gen false
  let tcp : AppVecTcpHost := { ss.tcp.host with device_mtu := s.cx.device_ip_mtu }
  let tcpSet := { ss.tcp with host := tcp }
  let base : AppVecSockets := { ss with tcp := tcpSet, udp := { sized.udp with udp := u } }
  let ready : AppVecSockets := { base with config_gen := gen }
  let out : AppVecSockets := { ready with
    tcp := { ready.tcp with due_at := 0#u64, input := true, touched := true } }
  have udpFrame' : out.udp.udp = { ss.udp.udp with
      rows := out.udp.udp.rows
      source4 := bareIpLoopbackCidr.address
      source6 := 0#u128
      addresses := s.stack.addresses
      size4_max := 1480#usize
      size6_max := 1460#usize } := by
    simpa only [out, ready, base, sized, sizedSockets, seed, seededSockets, sources] using udpFrame
  refine ⟨out, a', b', met', ?_, checkedRows, usedSource, rfl, rfl, rfl, flagA, flagB,
    rxA, rxB, txB, bytes, queued, frameA, frameB, udpFrame', auxFlag, genCall, rfl, rfl, rfl⟩
  unfold iface.InterfaceOf.sync_sockets_slow
  have readSource : Stack.impl.sources s.stack = ok (bareIpLoopbackCidr.address, 0#u128) :=
    congrArg ok sources
  have readSizes : Stack.impl.sizes s.stack = ok (1480#usize, 1460#usize) := congrArg ok sizes
  apply thenOk readSource
  apply thenOk readSizes
  apply thenOk (a := s.stack.last_now) rfl
  apply thenOk (a := s.stack.addresses) rfl
  apply thenOk (a := s.stack.addresses) rfl
  have sizeCallAtSource : sockets.udp.UdpSockets.set_sizes udpMemory
      { ss.udp with udp := { ss.udp.udp with
        source4 := bareIpLoopbackCidr.address, source6 := 0#u128, addresses := s.stack.addresses } }
      1480#usize 1460#usize s.stack.last_now = ok sized.udp := by
    simpa only [seed, seededSockets, sources] using sizeCall
  apply thenOk sizeCallAtSource
  apply thenOk checked
  have tcpCall : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory ss.tcp.host
      s.cx.device_ip_mtu = ok tcp := rfl
  apply thenOk tcpCall
  have bootCall : sockets.upper.SocketSet.has_ipv4_bootstrap vecTcpSocketsMemory udpMemory base = ok false :=
    bootOff
  apply thenOk bootCall
  apply thenOk (a := s.stack.config_gen) rfl
  apply thenOk genCall
  exact unblock_cold_owned ready tcpCold (deferred.trans udpCold)

#print axioms bare_ip_loopback_sync_sockets_slow

end StackGlue.Poll
