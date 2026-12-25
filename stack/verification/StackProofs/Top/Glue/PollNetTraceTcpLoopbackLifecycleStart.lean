import StackProofs.Effect.Stack.SetReceiveLimit
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycle
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleMtu
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeOpenThree
import StackProofs.Top.Glue.PollBareIpLoopbackConfiguredQuiet

/-! # The constructors, the two sockets, the listen and the connect

The loopback fixtures write the interface's MTU into TCP before they make the socket set. The public
constructors do not: the first connect does. Both ways reach the same table once it has connected. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

theorem listen_run {ss ssListen : AppVecSockets} {server : sockets.TcpHandle} {at_ : sockets.ListenEndpoint}
    (listen : ownedTcpListen ss server at_ = ok (.Ok (), ssListen)) :
    sockets.tcp_calls.TcpSockets.listen Net.tcp ss.tcp server at_ = ok (.Ok (), ssListen.tcp) ∧
      ssListen = { ss with tcp := ssListen.tcp } := by
  unfold ownedTcpListen sockets.SocketSet.tcp_mut at listen
  rw [Std.bind_ok] at listen
  simp only [Std.uncurry_apply_pair] at listen
  obtain ⟨⟨_, listening⟩, run, listened⟩ := Library.bind_ok_inv listen
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj listened
  exact ⟨run, rfl⟩

theorem connect_run {ss ssConnect : AppVecSockets} {client : sockets.TcpHandle} {cx cx' : iface.context.Context}
    {remote : sockets.Endpoint} {local_ : sockets.ListenEndpoint}
    (connect : ownedTcpConnect ss client cx remote local_ = ok (.Ok (), ssConnect, cx')) :
    sockets.tcp_calls.TcpSockets.connect Net.tcp ss.tcp client cx remote local_ = ok (.Ok (), ssConnect.tcp, cx') ∧
      ssConnect = { ss with tcp := ssConnect.tcp } := by
  unfold ownedTcpConnect sockets.SocketSet.tcp_mut at connect
  rw [Std.bind_ok] at connect
  simp only [Std.uncurry_apply_pair] at connect
  obtain ⟨⟨_, connecting, _⟩, run, connected⟩ := Library.bind_ok_inv connect
  obtain ⟨rfl, rest_⟩ := Library.ok_pair_inj connected
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest_
  exact ⟨run, rfl⟩

theorem home_octets : loopbackIpv4Octets = home := by
  apply Std.Array.ext
  rw [CodecMeaning.u32_to_be_bytes]
  rfl

/-- The calls of `Opening` up to the connect, from a constructed start. The connect leaves `connected`. -/
structure Began (rows : Usize) (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (id : U32)
    (tcpKey : Std.Array U8 32#usize) (serverPort clientPort : U16) (server client : sockets.TcpHandle)
    (iface1 : Net.Iface) (connected : Net.Sockets) where
  iface0 : Net.Iface
  (ss added₁ added₂ : Net.Sockets)
  (listening connecting : Net.TcpTable)
  start : PublicNetStart Net (rest iface0 ss)
  started : Started rows sources ports ipv4Ids id tcpKey start
  setIpAddrs : iface.InterfaceOf.set_ip_addrs iface0 bareIpLoopbackCidrs = ok (true, iface1)
  addServer : sockets.SocketSet.add_tcp Net.tcp Net.udp ss = ok (.Ok server, added₁)
  addClient : sockets.SocketSet.add_tcp Net.tcp Net.udp added₁ = ok (.Ok client, added₂)
  listen : sockets.tcp_calls.TcpSockets.listen Net.tcp added₂.tcp server ⟨none, serverPort⟩ =
    ok (.Ok (), listening)
  connect : sockets.tcp_calls.TcpSockets.connect Net.tcp listening client iface1.cx (ended serverPort)
    ⟨some (.V4 home), clientPort⟩ = ok (.Ok (), connecting, iface1.cx)
  whole : connected = { added₂ with tcp := connecting }

/-- The runs of a fixture, which has the MTU in TCP from the start, give the public ones. -/
private theorem began_of_runs {rows : Usize} {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Std.Array U8 32#usize} {serverPort clientPort : U16} {server client : sockets.TcpHandle}
    {iface0 iface1 : iface.InterfaceOf 7172#usize 6000#usize} {tcp0 tcp1 : AppVecTcpHost} {udp0 : AppVecUdpState}
    {ss0 ss1 ss2 ssListen ssConnect : AppVecSockets} {cfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas} {entries : alloc.vec.Vec sockets.TcpEntry}
    (sized : cfg.connections = rows ∧ cfg.receive_bytes = 8192#usize ∧ cfg.send_bytes = 8192#usize)
    (ifaceNew : iface.InterfaceOf.new 7172#usize 6000#usize bareIpLoopbackDevice none sources ports ipv4Ids
      ⟨[], none⟩ loopbackZeroInstant = ok (some iface0, ⟨[], none⟩))
    (setIpAddrs : iface.InterfaceOf.set_ip_addrs iface0 bareIpLoopbackCidrs = ok (true, iface1))
    (tcpNew : fictionet_layer_tcp.Tcp.new vecTcpMemory cfg tcpArenas tcpKey = ok (some tcp0))
    (tcpMtu : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp0 1500#u32 = ok tcp1)
    (udpNew : fictionet_layer_udp.Udp.new (vecUdpMemory .Off) loopbackUdpConfig
      (loopbackUdpHostCfg udpKey) loopbackUdpArenas = ok (some udp0))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory .Off) id (tcp1, entries)
      (udp0, loopbackUdpEntriesTwo) loopbackSocketCapacities = ok (.Ok ss0))
    (addServer : sockets.SocketSet.add_tcp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss0 = ok (.Ok server, ss1))
    (addClient : sockets.SocketSet.add_tcp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss1 = ok (.Ok client, ss2))
    (listen : ownedTcpListen ss2 server ⟨none, serverPort⟩ = ok (.Ok (), ssListen))
    (connect : ownedTcpConnect ssListen client iface1.cx ⟨loopbackIpv4Addr, serverPort⟩
      ⟨some loopbackIpv4Addr, clientPort⟩ = ok (.Ok (), ssConnect, iface1.cx)) :
    Nonempty (Began rows sources ports ipv4Ids id tcpKey serverPort clientPort server client iface1 ssConnect) := by
  have same_ : tcp0 = { tcp1 with device_mtu := tcp0.device_mtu } := by
    cases Library.ok_inj tcpMtu; rfl
  obtain ⟨listenRun, listened⟩ := listen_run listen
  obtain ⟨connectRun, connected⟩ := connect_run connect
  have made := socket_set_new_at_mtu sockNew tcp0.device_mtu
  rw [← same_] at made
  refine ⟨{
    iface0, ss := { ss0 with tcp := tableAtMtu ss0.tcp tcp0.device_mtu }
    added₁ := { ss1 with tcp := tableAtMtu ss1.tcp tcp0.device_mtu }
    added₂ := { ss2 with tcp := tableAtMtu ss2.tcp tcp0.device_mtu }
    listening := tableAtMtu ssListen.tcp tcp0.device_mtu
    connecting := ssConnect.tcp
    start := {
      address := none, linkSources := sources, ports, ipv4Ids, device := ⟨[], none⟩, now := loopbackZeroInstant
      fresh := iface0, receiveLimit := iface0.stack.link.receive_limit, id, tcpCfg := cfg, tcpArenas, tcpKey
      cookieKey := none, tcpFresh := tcp0, tcpHost := tcp0, tcpEntries := entries
      udpCfg := loopbackUdpConfig, udpHost := loopbackUdpHostCfg udpKey, udpArenas := loopbackUdpArenas
      udp := udp0, udpEntries := loopbackUdpEntriesTwo, caps := loopbackSocketCapacities
      ifaceNew, limited := StackEffect.set_receive_limit_kept iface0.stack, iface := rfl, tcpNew, installed := rfl, udpNew, socketsNew := made }
    started := ⟨rfl, rfl, rfl, rfl, rfl, rfl, sized.1, sized.2.1, sized.2.2⟩
    setIpAddrs
    addServer := add_tcp_at_mtu addServer _
    addClient := add_tcp_at_mtu addClient _
    listen := tcp_listen_at_mtu listenRun _
    connect := ?_
    whole := connected.trans (congrArg (fun s : AppVecSockets => { s with tcp := ssConnect.tcp }) listened) }⟩
  have run := tcp_connect_at_mtu connectRun tcp0.device_mtu
  unfold loopbackIpv4Addr at run
  rw [home_octets] at run
  exact run

/-- Two rows. -/
theorem began_two {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {id : U32}
    {tcpKey udpKey : Std.Array U8 32#usize} {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} (o : BareIpLoopbackTcpOpenedState f serverPort clientPort) :
    Nonempty (Began 2#usize sources ports ipv4Ids id tcpKey serverPort clientPort f.server f.client f.iface1 o.ssConnect) := by
  obtain ⟨row, tcpNew⟩ := f.tcpNew
  exact began_of_runs ⟨rfl, rfl, rfl⟩ f.ifaceNew f.ifaceSetIpAddrs tcpNew f.tcpMtu f.udpNew f.sockNew f.addServer f.addClient
    o.listenCall o.connectCall

/-- Three rows. -/
theorem began_three {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {id : U32}
    {tcpKey udpKey : Std.Array U8 32#usize} {f : BareIpLoopbackTcpThreeFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} (o : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort) :
    Nonempty (Began 3#usize sources ports ipv4Ids id tcpKey serverPort clientPort f.server f.client f.iface1 o.ssConnect) := by
  obtain ⟨row, tcpNew⟩ := f.tcpNew
  exact began_of_runs ⟨rfl, rfl, rfl⟩ f.ifaceNew f.ifaceSetIpAddrs tcpNew f.tcpMtu f.udpNew f.sockNew f.addServer f.addClient
    o.listenCall o.connectCall

#print axioms began_two
#print axioms began_three

end StackGlue.Poll.TcpLoopback
