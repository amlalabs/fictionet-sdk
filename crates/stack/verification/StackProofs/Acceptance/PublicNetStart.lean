import StackProofs.Acceptance.PublicProfile
import TcpLayer.Lemmas.Start.KeyedStart

/-! # Where a program starts

`PublicNetStart p state` holds the native constructor runs that made `state`: the
interface with its receive limit, the two tables, and the socket set. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

structure PublicNetStart (p : PublicProfile) (state : p.State) : Type where
  address : Option (Std.Array U8 6#usize)
  linkSources : fictionet_layer_link.Sources
  ports : fictionet_core.entropy.PortSource
  ipv4Ids : fictionet_core.entropy.Ipv4IdKey
  device : p.D
  now : time.Instant
  fresh : p.Iface
  receiveLimit : Usize
  id : U32
  tcpCfg : fictionet_layer_tcp.memory.Config
  tcpArenas : fictionet_layer_tcp.memory.Arenas p.TM p.B p.G p.C p.O
  tcpKey : Std.Array U8 32#usize
  cookieKey : Option TcpCookieKey
  (tcpFresh tcpHost : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O)
  tcpEntries : p.TE
  udpCfg : fictionet_layer_udp.memory.Config
  udpHost : fictionet_layer_udp.memory.HostConfig
  udpArenas : fictionet_layer_udp.memory.Arenas p.UM p.U p.P p.Rows p.Addr
  udp : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr
  udpEntries : p.UE
  caps : sockets.Capacities
  ifaceNew : iface.InterfaceOf.new p.R p.MB p.driver address linkSources ports ipv4Ids device now =
    ok (some fresh, state.dev)
  limited : Stack.set_receive_limit fresh.stack receiveLimit = ok state.ifaceState.stack
  /-- The rest of the interface is as it was made. -/
  iface : state.ifaceState = { fresh with stack := state.ifaceState.stack }
  tcpNew : fictionet_layer_tcp.Tcp.new p.tcp.fictionet_layer_tcpmemoryMemoryInst tcpCfg tcpArenas tcpKey =
    ok (some tcpFresh)
  installed : TcpLayerTopStart.InstallsCookieKey p.tcp.fictionet_layer_tcpmemoryMemoryInst tcpFresh tcpHost cookieKey
  udpNew : fictionet_layer_udp.Udp.new p.udp.fictionet_layer_udpmemoryMemoryInst udpCfg udpHost udpArenas =
    ok (some udp)
  socketsNew : sockets.SocketSet.new p.tcp p.udp id (tcpHost, tcpEntries) (udp, udpEntries) caps =
    ok (.Ok state.sockets)

end StackGlue.Poll
