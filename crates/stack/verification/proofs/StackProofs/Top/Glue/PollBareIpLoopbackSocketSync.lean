import StackProofs.Top.Glue.ClockedSockets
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
private abbrev payloadRead := mem.coreconvertAsRefSelf_PayloadSliceU8Inst

private abbrev metaWrite := mem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev payloadWrite := mem.coreconvertAsMutSelf_PayloadSliceU8Inst

/-- `ss` told of the interface `s`, whose one address is the loopback's: `rows` are UDP's checked rows, and
`generation` is the one the set then has. -/
abbrev loopbackTold {R MB : Usize} {TM UM TE B G C O UE U P Rows : Type} (s : iface.InterfaceOf R MB)
    (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows UdpAddresses) (rows : Rows) (generation : U64) :
    sockets.SocketSet TM UM TE B G C O UE U P Rows UdpAddresses :=
  { ss with
    tcp := { ss.tcp with
      host := { ss.tcp.host with device_mtu := s.cx.device_ip_mtu }
      due_at := 0#u64
      input := true
      touched := true }
    udp := { ss.udp with udp := { ss.udp.udp with
      rows
      source4 := bareIpLoopbackCidr.address
      source6 := 0#u128
      addresses := s.stack.addresses
      size4_max := 1480#usize
      size6_max := 1460#usize } }
    config_gen := generation }

/-- `ss` after `set_ip_addrs` gave the interface `s` the loopback's address: told of it, at its time, and pulled. -/
abbrev loopbackAddressed {R MB : Usize} {TM UM TE B G C O UE U P Rows : Type} (s : iface.InterfaceOf R MB)
    (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows UdpAddresses) (rows : Rows) (generation : U64) :
    sockets.SocketSet TM UM TE B G C O UE U P Rows UdpAddresses :=
  { loopbackTold s (clockedSockets ss s.stack.last_now s.clockMicros) rows generation with udp_quiet := true }

/-- Word that the way is free, to owned sockets with nothing deferred: TCP's next turn runs. -/
theorem owned_unblocked_cold (ss : AppVecSockets)
    (tcpCold : ss.tcp.host.deferred_mask = 0#u8) (udpCold : ss.udp.udp.deferred_at = core.num.U64.MAX) :
    sockets.upper.SocketSet.unblocked_cold vecTcpSocketsMemory udpMemory ss =
      ok { ss with tcp := { ss.tcp with due_at := 0#u64, input := true, touched := true } } := by
  unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
    sockets.udp.UdpSockets.unblock
  simp [tcpCold, udpCold]

/-- One sync of two owned UDP rows on the bare-IP loopback, from the check of each. -/
theorem bare_ip_loopback_sync_pair {R MB : Usize} (s : iface.InterfaceOf R MB) (ss : AppVecSockets)
    (rowA rowB a' b' : Row)
    (sources : s.stack.sources = (bareIpLoopbackCidr.address, 0#u128))
    (sizes : s.stack.sizes = (1480#usize, 1460#usize))
    (rows : ss.udp.udp.rows.slice.val = [rowA, rowB])
    (tcpCold : ss.tcp.host.deferred_mask = 0#u8)
    (udpCold : ss.udp.udp.deferred_at = core.num.U64.MAX)
    (bootOff : facade.has_aux_flag ss.config_gen = ok false)
    (checkedA : Socket.check_source metaRead metaWrite payloadRead payloadWrite mem.AddressListInst
      rowA bareIpLoopbackCidr.address 0#u128 s.stack.addresses = ok a')
    (checkedB : Socket.check_source metaRead metaWrite payloadRead payloadWrite mem.AddressListInst
      rowB bareIpLoopbackCidr.address 0#u128 s.stack.addresses = ok b') :
    ∃ (checked : alloc.vec.Vec Row) (generation : U64),
      iface.InterfaceOf.sync_sockets_slow vecTcpSocketsMemory udpMemory s ss =
        ok (loopbackTold s ss checked generation) ∧
      checked.slice.val = [a', b'] ∧
      facade.aux_gen_set s.stack.config_gen false = ok generation ∧
      facade.has_aux_flag generation = ok false := by
  obtain ⟨u, run, checkedRows, frame⟩ := bare_ip_loopback_check_pair (syncedUdp s ss.udp.udp s.stack.addresses)
    rowA rowB a' b' rows (congrArg Prod.fst sources) (congrArg Prod.snd sources) checkedA checkedB
  obtain ⟨generation, keeps, auxFlag⟩ := has_aux_flag_aux_gen_set s.stack.config_gen false
  refine ⟨u.rows, generation, ?_, checkedRows, keeps, auxFlag⟩
  simp only [syncedUdp, sources, sizes] at run frame
  exact sync_sockets_slow_iff.2 ⟨s.stack.addresses, u, false, generation,
    { stored := rfl
      checks := by unfold syncedUdp; rw [sources, sizes]; exact run
      flag := bootOff
      keeps
      unblocked := by rw [frame]; exact owned_unblocked_cold _ tcpCold udpCold }⟩

/-- The complete slow socket synchronization on the bare-IP fixture installs
the IPv4 source and both sizes, preserves the queued datagram, and marks the
UDP source held. The two transports start without deferred transmissions. -/
theorem bare_ip_loopback_sync_sockets_slow {R MB : Usize} (s : iface.InterfaceOf R MB) (ss : AppVecSockets)
    (rowA rowB : Row) (m : Meta) (met : Slice Meta) (pay : Slice U8)
    (sources : s.stack.sources = (bareIpLoopbackCidr.address, 0#u128))
    (sizes : s.stack.sizes = (1480#usize, 1460#usize))
    (rows : ss.udp.udp.rows.slice.val = [rowA, rowB])
    (tcpCold : ss.tcp.host.deferred_mask = 0#u8)
    (udpCold : ss.udp.udp.deferred_at = core.num.U64.MAX)
    (bootOff : facade.has_aux_flag ss.config_gen = ok false)
    (wildA : rowA.address = none) (wildB : rowB.address = none)
    (emptyB : rowB.tx.len = 0#usize)
    (view : UdpQueue.View metaRead payloadRead rowA.tx [m] met pay)
    (port : U16) (tos : U8) (hopLimit : Option U8) (df : fictionet_interface_datagrams.DfMode)
    (entry : m.entry = .Outbound port .Unchecked tos hopLimit df)
    (localAddr : m.local = .V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address))
    (ip : Array U8 4#usize) (remote : m.remote = .V4 ip) :
    ∃ (out : AppVecSockets) (rowA' rowB' : Row) (met' : Slice Meta),
      iface.InterfaceOf.sync_sockets_slow vecTcpSocketsMemory udpMemory s ss = ok out ∧
      out.udp.udp.rows.slice.val = [rowA', rowB'] ∧
      out.udp.udp.source4 = bareIpLoopbackCidr.address ∧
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
  obtain ⟨a', met', checkedA, flagA, rxA, bytes, queued, frameA⟩ :=
    bare_ip_loopback_check_queued_send rowA s.stack.addresses m met pay view wildA port tos hopLimit df entry
      localAddr ip remote
  obtain ⟨checked, generation, run, checkedRows, genCall, auxFlag⟩ := bare_ip_loopback_sync_pair s ss rowA rowB a' _
    sources sizes rows tcpCold udpCold bootOff checkedA
    (bare_ip_loopback_check_empty_send rowB s.stack.addresses wildB emptyB)
  exact ⟨_, a', _, met', run, checkedRows, rfl, rfl, flagA, rfl, rxA, rfl, rfl, bytes, queued, frameA, rfl, rfl,
    auxFlag, genCall, rfl, rfl, rfl⟩

#print axioms bare_ip_loopback_sync_pair
#print axioms bare_ip_loopback_sync_sockets_slow

end StackGlue.Poll
