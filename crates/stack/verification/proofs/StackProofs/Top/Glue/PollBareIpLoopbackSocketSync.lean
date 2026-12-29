import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.ClockedSockets
import StackProofs.Top.Glue.PollBareIpLoopbackUdpSizes
import StackProofs.Top.Glue.PollReceivePrepBootstrap

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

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
abbrev loopbackTold {R MB : Usize} {TM UM TE B G C O UE U P Rows : Type} (s : ifaceOn! lm R MB)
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
abbrev loopbackAddressed {R MB : Usize} {TM UM TE B G C O UE U P Rows : Type} (s : ifaceOn! lm R MB)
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
theorem bare_ip_loopback_sync_pair {R MB : Usize} (s : ifaceOn! lm R MB) (ss : AppVecSockets)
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
      iface.InterfaceOf.sync_sockets_slow lm.mem vecTcpSocketsMemory udpMemory s ss =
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

#print axioms bare_ip_loopback_sync_pair
end StackGlue.Poll
