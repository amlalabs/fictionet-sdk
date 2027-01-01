import StackProofs.Top.Glue.PollEntrySocketSyncReplay
import StackProofs.Top.Glue.SocketSync

/-! # What native `InterfaceOf.sync_sockets_slow` returns

The call takes the interface by shared reference and returns a socket set, so
the device context `s.cx` and the stack are the caller's own after it. These are
the fields of the returned set outside the UDP host. No socket is told an error. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {TM UM TE UE B G C O U P Rows Addr : Type}

/-- The returned socket set, outside its UDP host. -/
structure SyncSocketsSlowReturn
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : ifaceOn! lm im)
    (ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) : Prop where
  /-- Every field not named here is the one of `ss`. -/
  fields : ss' = { ss with
    tcp := { ss.tcp with host := ss'.tcp.host, due_at := 0#u64, input := true, touched := true }
    udp := { ss.udp with udp := ss'.udp.udp }
    config_gen := ss'.config_gen }
  /-- The TCP host is the old one at the device MTU of the context, unblocked. -/
  tcpHost : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked
    tcp.fictionet_layer_tcpmemoryMemoryInst
    { ss.tcp.host with device_mtu := s.cx.device_ip_mtu } = ok ss'.tcp.host
  deviceMtu : ss'.tcp.host.device_mtu = s.cx.device_ip_mtu
  /-- The generation is the stack's, and keeps whether a socket of `ss` acquires an address. -/
  generation : ∃ flag, sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp ss = ok flag ∧
    facade.aux_gen_set s.stack.config_gen flag = ok ss'.config_gen

private theorem tcp_unblocked_device_mtu
    {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {t t' : fictionet_layer_tcp.Tcp TM B G C O}
    (run : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked
      mem t = ok t') : t'.device_mtu = t.device_mtu := by
  unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked at run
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
    {s : ifaceOn! lm im}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (run : iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp s ss = ok ss') :
    SyncSocketsSlowReturn tcp udp s ss ss' := by
  obtain ⟨addrs, checked, acquiring, generation, sync⟩ := sync_sockets_slow_iff.mp run
  have run := sync.unblocked
  unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input
    sockets.udp.UdpSockets.unblock at run
  simp only [Std.bind_ok] at run
  obtain ⟨host, unblocked, run⟩ := Library.bind_ok_inv run
  obtain ⟨last, udpUnblocked, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  have moved : last = { ss.udp with udp := last.udp } := by
    split at udpUnblocked
    · unfold sockets.udp.UdpSockets.unblock_cold at udpUnblocked
      obtain ⟨_, _, udpUnblocked⟩ := Library.bind_ok_inv udpUnblocked
      obtain rfl := Library.ok_inj udpUnblocked
      rfl
    · obtain rfl := Library.ok_inj udpUnblocked
      rfl
  refine ⟨?_, unblocked, tcp_unblocked_device_mtu unblocked, acquiring, sync.flag, sync.keeps⟩
  exact congrArg (fun set : sockets.udp.UdpSockets UM UE U P Rows Addr =>
    ({ ss with tcp := { ss.tcp with host, due_at := 0#u64, input := true, touched := true }, udp := set
               config_gen := generation } : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)) moved

#print axioms sync_sockets_slow_return

end StackGlue.Poll
