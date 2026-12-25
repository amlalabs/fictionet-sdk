import StackProofs.Top.Glue.PollConfiguredBundleOfNew
import StackProofs.Top.Glue.PollConfiguredEvolvingLinkPacks
import StackProofs.Top.Glue.PollConfiguredUdpBundle

/-! Native initialization with evolving Link and UDP on every supported medium. -/

open Aeneas Aeneas.Std Result fictionet_stack UdpLayerTop
open Machines Machines.Calls StackEffect.StorageSliceVec
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Construct the joined seed with the actual Link medium, a caller-supplied
IP pack, and the evolving UDP pack proved from the native constructor. -/
theorem configured_evolving_init_seed_of_new
    {E₂ : Type}
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config} {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (ipPack : IpBundlePack R MB s.stack.ip s.cx.device_ip_mtu E₂) :
    ∃ (linkCfg : _root_.Link.Calls.Config) (link₀ : StackDriven.LinkState)
      (linkPack : LinkBundlePack link₀ s.cx.device_ip_mtu LinkConfigEv)
      (udpCfgLive : UdpLayerSim.Cfg) (udpCount : Usize) (udpFacts : Udp.Host.Facts)
      (udpPack : UdpBundlePack Udp ss.udp.udp UdpConfiguredEvent),
      linkCfg.deviceMtu = s.cx.device_ip_mtu.val ∧
      linkPack.r₁ = linkConfigRfc linkCfg ∧
      linkPack.Rel₁ = configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium ∧
      UdpLayerTop.LayerFactsOf udpCfgLive udpFacts ∧
      udpPack.r₄ = udpConfiguredForm udpFacts udpCfgLive ∧
      udpPack.Rel₄ = UdpConfiguredStableRel Udp udpCfgLive udpFacts udpCount ∧
      ConfiguredInitSeed R MB tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss
        link₀ linkPack ipPack udpPack := by
  obtain ⟨linkCfg, link₀, linkPack, mtu, linkEq, linkZero, linkForm, linkRel, advance⟩ :=
    configuredLinkBundlePack_of_iface_new ifaceNew
  have sameUdp := (socket_set_new_fields sockNew).udpLayerEq
  subst udpState
  obtain ⟨udpCfgLive, udpCount, udpPack, layerFacts, udpForm, udpRel⟩ :=
    udpConfiguredBundlePack_of_new udpLaws startUdp
  have seed := configured_init_seed_of_new tcpLaws ifaceNew linkEq linkZero
    startTcp installed onDevice sockNew linkPack advance ipPack udpPack
  exact ⟨linkCfg, link₀, linkPack, udpCfgLive, udpCount, _, udpPack,
    mtu, linkForm, linkRel, layerFacts, udpForm, udpRel, seed⟩

#print axioms configured_evolving_init_seed_of_new

end StackGlue.Poll
