import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore
import StackProofs.Top.Glue.PollConfiguredEvolvingLinkPacks
import StackProofs.Top.Glue.PollConfiguredIpStart
import StackProofs.Top.Glue.PollConfiguredIpCommit

/-! Native configuration batch laws for the evolving poll relations. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open FictionetSpec.Ip.Host UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- All constructor-selected Link relations admit native configuration, using
the staged clock law on IPv6-capable Ethernet and the direct laws otherwise. -/
def configuredLinkStagedClockLaws (R MB : Usize) (cfg : _root_.Link.Calls.Config)
    (deviceMtu : U32) (medium : fictionet_layer_link.Medium) :
    LinkStagedClockLaws R MB (configuredLinkRelForMedium cfg deviceMtu medium) := by
  cases medium with
  | Ip =>
    apply linkStagedClockLaws_of_direct
    intro before out addrs4 addrs4Len addrs6 addrs6Len routing log history related _ returned
    obtain ⟨events, kept, _, _, _, _, _⟩ :=
      stack_configure_link_preserves_bareIpConfigRel returned related
    exact ⟨events, kept⟩
  | Ethernet =>
    by_cases ipv6 : 1280 ≤ deviceMtu.val
    · simpa only [configuredLinkRelForMedium, ite_eq_left ipv6] using
        linkStagedClockLaws_of_ethernetClock R MB cfg
    · simp only [configuredLinkRelForMedium, ite_eq_right ipv6]
      apply linkStagedClockLaws_of_direct
      intro before out addrs4 addrs4Len addrs6 addrs6Len routing log history related _ returned
      obtain ⟨events, kept, _, _, _, _⟩ :=
        stack_configure_link_preserves_disabledV6EthConfigRel returned related
      exact ⟨events, kept⟩

/-- The native whole-configuration batch law follows from the exact evolved
IP commit replay. -/
theorem ipConfigureCommitStep_of_evolvedRel
    (c : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six : Whole.Six) (ctor : Whole.State → Prop) :
    IpConfigureCommitStep (R := R) (MB := MB) (IpEvolvedRel c e4 g4 g6 six ctor) := by
  intro before out addrs4 addrs4Len addrs6 addrs6Len routing log history related returned
  exact ⟨_, (related.configure_result returned).2.2.2.2⟩

/-- Supply the native poll configuration batch laws from the evolving Link
and IP relations and fixed-device TCP relation. UDP supplies the evidence for
its native whole-sync operation. -/
def NativeConfigBatchLaws.of_evolving
    {TM UM TE UE B G C O U P Rows Addr E₄ : Type}
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (tcpCfg : fictionet_layer_tcp.memory.Config) (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey)
    (deviceMtu : U32) (medium : fictionet_layer_link.Medium) (linkCfg : _root_.Link.Calls.Config)
    (ipCfg : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six : Whole.Six) (ctor : Whole.State → Prop)
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List UdpPullHistoryItem → Prop}
    (udpSync : StagedUdpSyncBatchStep (R := R) (MB := MB) tcp udp Rel₄) :
    NativeConfigBatchLaws R MB tcp udp deviceMtu false
      (configuredLinkRelForMedium linkCfg deviceMtu medium)
      (IpEvolvedRel ipCfg e4 g4 g6 six ctor)
      (TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
        tcpLaws tcpCfg tcpKey cookieKey deviceMtu) Rel₄ where
  event active := IpEvolvedEv.normal (.setAcquiring4 active)
  ipAcquire := ipEvolvedRel_acquireStep ipCfg e4 g4 g6 six ctor
  ipConfigure := ipConfigureCommitStep_of_evolvedRel ipCfg e4 g4 g6 six ctor
  linkLaws := configuredLinkStagedClockLaws R MB linkCfg deviceMtu medium
  udpSyncBatch := fun lower sockets _ history returned => udpSync lower sockets history returned
  fixedTcp := by
    intro _ _ _ _ related
    obtain ⟨_, _, topInv, _, _, _, _⟩ := related
    exact topInv.clock_inv.device_mtu_eq
  tcpSync := by simp

#print axioms configuredLinkStagedClockLaws
#print axioms ipConfigureCommitStep_of_evolvedRel
#print axioms NativeConfigBatchLaws.of_evolving

end StackGlue.Poll
