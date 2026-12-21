import StackProofs.Top.Glue.PollEntrySocketSyncReplay
import StackProofs.Top.Glue.SocketUdpSizesNotes

/-! # What native `InterfaceOf.sync_sockets_slow` returns

The call takes the interface by shared reference and returns a socket set, so
the device context `s.cx` and the stack are the caller's own after it. These are
the fields of the returned set outside the UDP host. The entries take IP's refusals of queued
datagrams from the drains around the new sizes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

/-- What a slow sync of `s` notes in the UDP sockets' entries. The pulls before the new sizes run
with the sources and addresses of `s`, the later ones with the new sizes too. -/
def UdpSyncNoted (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : iface.InterfaceOf R MB)
    (before after : sockets.udp.UdpSockets UM UE U P Rows Addr) : Prop :=
  ∃ addrs' uPre uSized uDrained preReports postReports,
    udp.set_addresses before.udp.addresses s.stack.addresses = ok addrs' ∧
    UdpRefusalPulls udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now
      { before.udp with source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs' }
      preReports uPre ∧
    fictionet_layer_udp.Udp.set_sizes udp.fictionet_layer_udpmemoryMemoryInst uPre
      s.stack.sizes.1 s.stack.sizes.2 = ok uSized ∧
    UdpRefusalPulls udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now uSized postReports uDrained ∧
    UdpSetAfter udp { before with payload4_max := after.payload4_max, payload6_max := after.payload6_max }
      after after.udp (preReports ++ postReports)

/-- The returned socket set, outside its UDP host. -/
structure SyncSocketsSlowReturn
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : iface.InterfaceOf R MB)
    (ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) : Prop where
  /-- Every field not named here is the one of `ss`. -/
  fields : ss' = { ss with
    tcp := { ss.tcp with host := ss'.tcp.host, due_at := 0#u64, input := true, touched := true }
    udp := { ss.udp with
      udp := ss'.udp.udp, entries := ss'.udp.entries
      payload4_max := ss'.udp.payload4_max, payload6_max := ss'.udp.payload6_max }
    config_gen := ss'.config_gen }
  /-- The entries: the refusals both drains pulled, noted in order. -/
  noted : UdpSyncNoted udp s ss.udp ss'.udp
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
  obtain ⟨addrs', address, run⟩ := Library.bind_ok_inv run
  obtain ⟨sized, sizes, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, mtu, run⟩ := Library.bind_ok_inv run
  obtain ⟨flag, boot, run⟩ := Library.bind_ok_inv run
  obtain ⟨config, gen, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj mtu
  obtain ⟨uPre, uSized, pre, post, prePulls, resized, postPulls, max4, max6, noted⟩ := set_sizes_noted sizes
  have noted : UdpSetAfter udp
      { ss.udp with payload4_max := sized.payload4_max, payload6_max := sized.payload6_max } sized
      sized.udp (pre ++ post) := noted
  unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input
    sockets.udp.UdpSockets.unblock at run
  simp only [Std.bind_ok] at run
  obtain ⟨host, unblocked, run⟩ := Library.bind_ok_inv run
  obtain ⟨last, udpUnblocked, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  have moved : last = { sized with udp := last.udp } := by
    split at udpUnblocked
    · unfold sockets.udp.UdpSockets.unblock_cold at udpUnblocked
      obtain ⟨_, _, udpUnblocked⟩ := Library.bind_ok_inv udpUnblocked
      obtain rfl := Library.ok_inj udpUnblocked
      rfl
    · obtain rfl := Library.ok_inj udpUnblocked
      rfl
  have noted := noted.with_udp last.udp
  rw [← moved] at noted
  have same4 : last.payload4_max = sized.payload4_max := by rw [moved]
  have same6 : last.payload6_max = sized.payload6_max := by rw [moved]
  rw [← same4, ← same6] at noted
  rw [← same4] at max4
  rw [← same6] at max6
  refine ⟨?_, ⟨addrs', uPre, uSized, _, pre, post, address, prePulls, resized, postPulls, noted⟩, unblocked,
    tcp_unblocked_device_mtu unblocked, max4, max6, flag, boot, gen⟩
  dsimp only
  exact congrArg (fun set : sockets.udp.UdpSockets UM UE U P Rows Addr =>
    ({ ss with tcp := { ss.tcp with host, due_at := 0#u64, input := true, touched := true }, udp := set
               config_gen := config } : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)) noted.fields

#print axioms sync_sockets_slow_return

end StackGlue.Poll
