import NetProofs.Acceptance.NewNetwork
import TcpLayer.Top.Limits

/-! # Each call on the settings changes its own and no other

The one place the bodies of `Limits::new` and of `Limits`' and `Builder`'s
setters are opened. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open SameVec (thenOk)

set_option autoImplicit false

namespace NetAccept

theorem settings_kept : SettingsKept native where
  noSockets := by
    obtain ⟨runs, counted, is⟩ := TcpLayerTop.runs_for_val 65536#usize
    have : runs = 62#usize := by scalar_tac
    subst this
    unfold native fictionet_net.net.limits.Limits.new
    exact thenOk counted (by simp only [fictionet_layer_tcp.memory.EARLY_RUNS, fictionet_layer_tcp.RESETS,
      fictionet_layer_ip.icmp.QUEUE])
  tcpSockets _ _ := by
    unfold native fictionet_net.net.limits.Limits.tcp_sockets
    rfl
  tcpReceiveBytes _ _ := by
    unfold native fictionet_net.net.limits.Limits.tcp_receive_bytes
    rfl
  tcpSendBytes _ octets := by
    obtain ⟨runs, counted, meaning⟩ := TcpLayerTop.runs_for_val octets
    refine ⟨runs, meaning, ?_⟩
    unfold native fictionet_net.net.limits.Limits.tcp_send_bytes
    exact thenOk counted rfl
  tcpEarlyRuns _ _ := by
    unfold native fictionet_net.net.limits.Limits.tcp_early_runs
    rfl
  tcpResets _ _ := by
    unfold native fictionet_net.net.limits.Limits.tcp_resets
    rfl
  udpSockets _ _ := by
    unfold native fictionet_net.net.limits.Limits.udp_sockets
    rfl
  udpDatagrams _ _ := by
    unfold native fictionet_net.net.limits.Limits.udp_datagrams
    rfl
  udpQueueBytes _ _ := by
    unfold native fictionet_net.net.limits.Limits.udp_queue_bytes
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
  builder _ _ _ := by
    unfold native
      fictionet_net.net.NetOwnedTcpBorrowedOwnedUdpBorrowedNoHeapFalseOwnedLinkBorrowedOwnedIpBorrowedBlockTcpEntryBorrowedBlockU8BorrowedBlockRunBorrowedBlockConnBlockU8BorrowedBlockRunBorrowedBorrowedBlockOwedBorrowedTableUdpEntryBorrowedBlockMetaBorrowedBlockU8BorrowedOnHeapSocketBlockMetaBorrowedBlockU8BorrowedBorrowedNoHeapAddressesArrayU324ArrayU1284ArrayU324BlockNeighbourBorrowedArrayOwn4BlockNeighbour6BorrowedArrayRouter62ArrayDest68ArrayOwed8BlockOwedUpBorrowedArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4BlockU8BorrowedBlockMessageBorrowedBlockU8BorrowedArrayPathMtu461ArrayPmtu661.builder
      fictionet_net.net.builder.BuilderGlobalFalse.new
    exact thenOk (a := .mk) rfl rfl
  synCookies _ _ := by
    unfold native fictionet_net.net.builder.Builder.syn_cookies entropy.CookieKey.new
    exact thenOk rfl rfl
  receiveLimit _ _ := by
    unfold native fictionet_net.net.builder.Builder.impl.receive_limit
    rfl
  allocator _ _ _ := by
    unfold native fictionet_net.net.builder.Builder.impl.allocator
    rfl
  acquiring _ := by
    unfold native fictionet_net.net.builder.Builder.acquiring fictionet_net.net.builder.Builder.with_types
    rfl

end NetAccept
