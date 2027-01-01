import NetProofs.Acceptance.NewNetwork

/-! # Each call on the settings changes its own and no other

The one place the bodies of `Limits::new` and of the setters of the sizes, of `Limits` and of `Builder` are opened. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open SameVec (thenOk)

set_option autoImplicit false

namespace NetAccept

/-- `Limits::new`. -/
private theorem limits_new : fictionet_net.net.limits.Limits.new = ok {
    tcp := .from [] (by simp), udp := .from [] (by simp), resets := 4#usize
    neighbors := .ForSockets, packet_bytes := 1500#usize, icmp_messages := 16#usize } := by
  unfold fictionet_net.net.limits.Limits.new
  simp only [fictionet_layer_tcp.RESETS, fictionet_net.net.limits.MESSAGES, fictionet_layer_ip.icmp.QUEUE]
  exact thenOk rfl (thenOk rfl rfl)

theorem settings_kept : SettingsKept native where
  tcpBuffers := by
    unfold native sockets.layout.TcpBuffers.new
    simp only [fictionet_layer_tcp.memory.EARLY_RUNS, defaultTcp]
  tcpReceiveBytes _ _ := by
    unfold native sockets.layout.TcpBuffers.impl.receive_bytes
    rfl
  tcpSendBytes _ _ := by
    unfold native sockets.layout.TcpBuffers.impl.send_bytes
    rfl
  tcpEarlyRuns _ _ := by
    unfold native sockets.layout.TcpBuffers.impl.early_runs
    rfl
  udpBuffers := by
    unfold native sockets.layout.UdpBuffers.new
    rfl
  udpDatagrams _ _ := by
    unfold native sockets.layout.UdpBuffers.impl.datagrams
    rfl
  udpBytes _ _ := by
    unfold native sockets.layout.UdpBuffers.impl.bytes
    rfl
  noSockets := limits_new
  tcpSockets _ _ := by
    unfold native fictionet_net.net.limits.Limits.impl.tcp
    rfl
  udpSockets _ _ := by
    unfold native fictionet_net.net.limits.Limits.impl.udp
    rfl
  tcpResets _ _ := by
    unfold native fictionet_net.net.limits.Limits.tcp_resets
    rfl
  neighbors _ _ := by
    unfold native fictionet_net.net.limits.Limits.impl.neighbors
    rfl
  packetBytes _ _ := by
    unfold native fictionet_net.net.limits.Limits.impl.packet_bytes
    rfl
  icmpMessages _ _ := by
    unfold native fictionet_net.net.limits.Limits.impl.icmp_messages
    rfl
  builder _ _ := by
    unfold native fictionet_net.net.NetOwnedTcpBorrowedNoHeapOwnedUdpBorrowedNoHeapFalseOwnedLinkBorrowedOwnedIpBorrowedOnHeapU8BorrowedNoHeapTableTcpEntryBorrowedBlockU8BorrowedBlockRunBorrowedOnHeapConnBlockU8BorrowedBlockRunBorrowedBorrowedNoHeapBlockOwedBorrowedTableUdpEntryBorrowedBlockMetaBorrowedBlockU8BorrowedOnHeapSocketBlockMetaBorrowedBlockU8BorrowedBorrowedNoHeapAddressesArrayU324ArrayU1284ArrayU324BlockNeighbourBorrowedBoxedArrayOwn4BorrowedBlockNeighbour6BorrowedArrayRouter62BoxedArrayDest68BorrowedBoxedArrayOwed8BorrowedBlockOwedUpBorrowedArrayCidr44ArrayCidr64BoxedArrayRoute48BorrowedBoxedArrayRoute68BorrowedBoxedArraySlot4BorrowedBlockU8BorrowedBlockMessageBorrowedOnHeapU8BorrowedNoHeapBoxedArrayPathMtu461BorrowedBoxedArrayPmtu661Borrowed.builder fictionet_net.net.builder.BuilderMFalse.new fictionet_net.net.builder.CapacityGlobal.NEW
    rw [limits_new]
    exact thenOk (thenOk rfl (thenOk (a := .mk) rfl rfl)) rfl
  builderIn _ _ _ := by
    unfold native fictionet_net.net.NetOwnedTcpBorrowedNoHeapOwnedUdpBorrowedNoHeapFalseOwnedLinkBorrowedOwnedIpBorrowedOnHeapU8BorrowedNoHeapTableTcpEntryBorrowedBlockU8BorrowedBlockRunBorrowedOnHeapConnBlockU8BorrowedBlockRunBorrowedBorrowedNoHeapBlockOwedBorrowedTableUdpEntryBorrowedBlockMetaBorrowedBlockU8BorrowedOnHeapSocketBlockMetaBorrowedBlockU8BorrowedBorrowedNoHeapAddressesArrayU324ArrayU1284ArrayU324BlockNeighbourBorrowedBoxedArrayOwn4BorrowedBlockNeighbour6BorrowedArrayRouter62BoxedArrayDest68BorrowedBoxedArrayOwed8BorrowedBlockOwedUpBorrowedArrayCidr44ArrayCidr64BoxedArrayRoute48BorrowedBoxedArrayRoute68BorrowedBoxedArraySlot4BorrowedBlockU8BorrowedBlockMessageBorrowedOnHeapU8BorrowedNoHeapBoxedArrayPathMtu461BorrowedBoxedArrayPmtu661Borrowed.builder_in fictionet_net.net.builder.BuilderMFalse.new
    rfl
  synCookies _ _ := by
    unfold native fictionet_net.net.builder.Builder.syn_cookies entropy.CookieKey.new
    exact thenOk rfl rfl
  receiveLimit _ _ := by
    unfold native fictionet_net.net.builder.Builder.impl.receive_limit
    rfl
  acquiring _ := by
    unfold native fictionet_net.net.builder.Builder.acquiring
    rfl
  tcpCapacity _ _ := by
    unfold native fictionet_net.net.builder.BuilderCapacityACQUIRE.tcp_capacity
    rfl
  udpCapacity _ _ := by
    unfold native fictionet_net.net.builder.BuilderCapacityACQUIRE.udp_capacity
    rfl
  heapResets _ _ := by
    unfold native fictionet_net.net.builder.BuilderCapacityACQUIRE.tcp_resets
    rfl
  heapNeighbors _ _ := by
    unfold native fictionet_net.net.builder.BuilderCapacityACQUIRE.neighbors
    rfl
  heapPacketBytes _ _ := by
    unfold native fictionet_net.net.builder.BuilderCapacityACQUIRE.packet_bytes
    rfl
  heapIcmpMessages _ _ := by
    unfold native fictionet_net.net.builder.BuilderCapacityACQUIRE.icmp_messages
    rfl
  allocator _ _ _ := by
    unfold native fictionet_net.net.builder.BuilderCapacityACQUIRE.allocator
    rfl

end NetAccept
