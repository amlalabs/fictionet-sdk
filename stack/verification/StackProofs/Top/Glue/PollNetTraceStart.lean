import StackProofs.Top.Glue.PollNetTraceReached
import TcpLayer.Lemmas.Start.KeyedStart

/-! # Where a public trace starts

`PublicNetStart p state` holds the native constructor runs that made `state`: the
interface with its receive limit, the two tables, and the socket set. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

structure PublicNetStart (p : PublicProfile) (state : p.State) : Type where
  address : Option (Std.Array U8 6#usize)
  linkSources : fictionet_layer_link.Sources
  ports : fictionet_core.entropy.PortSource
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
  ifaceNew : iface.InterfaceOf.new p.R p.MB p.driver address linkSources ports device now =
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

/-- The model of a fresh network: the settings it was made with, and nothing on record. -/
structure PublicProfile.InitialModel (p : PublicProfile) {state : p.State} (start : PublicNetStart p state)
    (m : PublicModel p) : Prop where
  mtu : m.base.mtu = state.ifaceState.cx.device_ip_mtu
  medium : m.base.medium = state.ifaceState.stack.link.medium
  tcpCfg : m.base.tcpCfg = start.tcpCfg
  tcpKey : m.base.tcpKey = start.tcpKey
  cookieKey : m.base.cookieKey = start.cookieKey
  udpRows : (udpRowsOf p.udp).count state.sockets.udp.udp.rows = ok m.base.udpRows
  link : m.linkEvents = []
  ipLog : m.ipLog = []
  ip : m.ipEvents = []
  tcp : m.tcpEvents = []
  udp : m.udp.log = []
  accepted : m.accepted = []
  ended : m.ended = []
  /-- IP as the constructor made it, which made no control message yet. -/
  owed : m.owed = .start state.ifaceState.stack.ip

end StackGlue.Poll
