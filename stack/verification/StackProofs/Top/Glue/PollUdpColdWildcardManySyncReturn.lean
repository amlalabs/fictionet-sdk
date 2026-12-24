import StackProofs.Top.Glue.PollEntrySocketSyncReplay
import StackProofs.Top.Glue.SocketSync

/-! # What native `InterfaceOf.sync_sockets_slow` returns

The call takes the interface by shared reference and returns a socket set, so
the device context `s.cx` and the stack are the caller's own after it. These are
the fields of the returned set outside the UDP host. No socket is told an error. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

/-- The returned socket set, outside its UDP host. -/
structure SyncSocketsSlowReturn
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : iface.InterfaceOf R MB)
    (ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) : Prop where
  /-- Every field not named here is the one of `ss`. -/
  fields : ss' = { ss with
    tcp := { ss.tcp with host := ss'.tcp.host, due_at := 0#u64, input := true, touched := true }
    udp := { ss.udp with
      udp := ss'.udp.udp
      payload4_max := ss'.udp.payload4_max, payload6_max := ss'.udp.payload6_max }
    config_gen := ss'.config_gen }
  /-- The TCP host is the old one at the device MTU of the context, unblocked. -/
  tcpHost : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
    tcp.fictionet_layer_tcpmemoryMemoryInst
    { ss.tcp.host with device_mtu := s.cx.device_ip_mtu } = ok ss'.tcp.host
  deviceMtu : ss'.tcp.host.device_mtu = s.cx.device_ip_mtu
  payload4 : sockets.udp.payload_max s.stack.sizes.1 fictionet_layer_udp.LENGTH4_MAX =
    ok ss'.udp.payload4_max
  payload6 : sockets.udp.payload_max s.stack.sizes.2 fictionet_layer_udp.LENGTH6_MAX =
    ok ss'.udp.payload6_max
  /-- The generation is the stack's, with the auxiliary flag `ss` had. -/
  generation : ∃ flag, facade.has_aux_flag ss.config_gen = ok flag ∧
    facade.aux_gen_set s.stack.config_gen flag = ok ss'.config_gen

private theorem tcp_unblocked_device_mtu
    {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    (run : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
      mem t = ok t') : t'.device_mtu = t.device_mtu := by
  unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked at run
  split at run
  · unfold fictionet_layer_tcp.Tcp.clear_deferred at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      rw [← Library.ok_inj run]
    · rw [← Library.ok_inj run]
  · rw [← Library.ok_inj run]

/-- Any successful `sync_sockets_slow`, with no premise on storage. -/
theorem sync_sockets_slow_return
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    SyncSocketsSlowReturn tcp udp s ss ss' := by
  obtain ⟨addrs, checked, payload4, payload6, acquiring, generation, sync⟩ := sync_sockets_slow_iff.mp run
  have run := sync.unblocked
  unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input
    sockets.udp.UdpSockets.unblock at run
  simp only [Std.bind_ok] at run
  obtain ⟨host, unblocked, run⟩ := Library.bind_ok_inv run
  obtain ⟨last, udpUnblocked, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  have moved : last = { ss.udp with udp := last.udp, payload4_max := payload4, payload6_max := payload6 } := by
    split at udpUnblocked
    · unfold sockets.udp.UdpSockets.unblock_cold at udpUnblocked
      obtain ⟨_, _, udpUnblocked⟩ := Library.bind_ok_inv udpUnblocked
      obtain rfl := Library.ok_inj udpUnblocked
      rfl
    · obtain rfl := Library.ok_inj udpUnblocked
      rfl
  have four : last.payload4_max = payload4 := by rw [moved]
  have six : last.payload6_max = payload6 := by rw [moved]
  refine ⟨?_, unblocked, tcp_unblocked_device_mtu unblocked, sync.longest4.trans (congrArg ok four.symm),
    sync.longest6.trans (congrArg ok six.symm), acquiring, sync.flag, sync.keeps⟩
  dsimp only
  rw [four, six]
  exact congrArg (fun set : sockets.udp.UdpSockets UM UE U P Rows Addr =>
    ({ ss with tcp := { ss.tcp with host, due_at := 0#u64, input := true, touched := true }, udp := set
               config_gen := generation } : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)) moved

#print axioms sync_sockets_slow_return

end StackGlue.Poll
