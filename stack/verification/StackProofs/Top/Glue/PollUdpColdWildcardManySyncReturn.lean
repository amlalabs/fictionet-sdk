import StackProofs.Top.Glue.PollEntrySocketSyncReplay

/-! # What native `InterfaceOf.sync_sockets_slow` returns

The call takes the interface by shared reference and returns a socket set, so
the device context `s.cx` and the stack are the caller's own after it. These are
the fields of the returned set outside the UDP host. -/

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
      udp := ss'.udp.udp, payload4_max := ss'.udp.payload4_max, payload6_max := ss'.udp.payload6_max }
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
  unfold iface.InterfaceOf.sync_sockets_slow Stack.impl.sources Stack.impl.sizes
    Stack.impl.last_now Stack.impl.addresses Stack.impl.config_gen at run
  simp only [Std.bind_ok] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, sizes, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, mtu, run⟩ := Library.bind_ok_inv run
  obtain ⟨flag, boot, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, gen, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj mtu
  unfold sockets.udp.UdpSockets.set_sizes at sizes
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, loop, sizes⟩ :=
    Library.bind_ok_inv sizes
  obtain ⟨_, _, sizes⟩ := Library.bind_ok_inv sizes
  obtain ⟨_, max4, sizes⟩ := Library.bind_ok_inv sizes
  obtain ⟨_, max6, sizes⟩ := Library.bind_ok_inv sizes
  obtain ⟨_, _, sizes⟩ := Library.bind_ok_inv sizes
  obtain rfl := Library.ok_inj sizes
  obtain ⟨_, _, set_, entries, count, queueEntries, queueBytes⟩ := set_sizes_loop0_to_drain _ _ _ _ loop
  unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input
    sockets.udp.UdpSockets.unblock at run
  simp only [Std.bind_ok] at run
  obtain ⟨host, unblocked, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, udpUnblocked, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  dsimp only at set_ entries count queueEntries queueBytes
  subst set_ entries count queueEntries queueBytes
  have mtuKept := tcp_unblocked_device_mtu unblocked
  split at udpUnblocked
  · unfold sockets.udp.UdpSockets.unblock_cold at udpUnblocked
    obtain ⟨_, _, udpUnblocked⟩ := Library.bind_ok_inv udpUnblocked
    obtain rfl := Library.ok_inj udpUnblocked
    exact ⟨rfl, unblocked, mtuKept, max4, max6, flag, boot, gen⟩
  · obtain rfl := Library.ok_inj udpUnblocked
    exact ⟨rfl, unblocked, mtuKept, max4, max6, flag, boot, gen⟩

#print axioms sync_sockets_slow_return

end StackGlue.Poll
