import StackProofs.Acceptance.PublicCall
import StackProofs.Top.Glue.PollEgressState

/-! # That a public call returns

`PublicAsk p` is what a caller hands to a public call: the constructor of `PublicCall` with
its arguments and without its answer. `ask.Returns before` says that the native call, run on these
arguments at the state `before`, returns. `PublicAsk.Returns.call` reads it back as a `PublicCall`
with exactly this ask, so no call of the trace is left out and none is another one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- What a caller hands to a public call. -/
inductive PublicAsk (p : PublicProfile) : Type where
  | poll (timestamp : fictionet_core.Time)
  | pollIngressSingle (timestamp : fictionet_core.Time)
  | pollEgress (timestamp : fictionet_core.Time)
  | pollAt (timestamp : fictionet_core.Time)
  | pollDelay (timestamp : fictionet_core.Time)
  | setIpAddrs (cidrs : Slice fictionet_core.addresses.Cidr)
  | setRoutes (routes : Slice fictionet_layer_ip.given.GivenRoute)
  | applyRoutes
  | setAnyIp (on : Bool)
  | joinGroup4 (group : U32)
  | joinGroup6 (group : U128)
  | leaveGroup4 (group : U32)
  | leaveGroup6 (group : U128)
  | setReceiveLimit (limit : Usize)
  | setReassemblyTimeout (timeout : core.time.Duration)
  | setHardwareAddr (address : Option (Std.Array U8 6#usize))
  | learnNeighbour4 (address : U32) (link : Std.Array U8 6#usize)
  | sourceFor (remote : fictionet_core.addresses.Address)
  | readNow
  | readAddressing
  | readIpAddrs
  | readRoutes
  | readHardwareAddr
  | readMedium
  | readReceiveLimit
  | readReassemblyTimeout
  | readAnyIp
  | hasGroup4 (group : U32)
  | hasGroup6 (group : U128)
  | udpMaxSizes (source : fictionet_core.addresses.Address) (remote : fictionet_core.addresses.Address) (tos :
    U8)
  | addTcp (buffers : sockets.layout.TcpBuffers)
  | removeTcp (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
  | releaseTcp (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
  | openListener («local» : sockets.ListenEndpoint) (backlog : Usize) (buffers : sockets.layout.TcpBuffers)
    (options : sockets.tcp.TcpOptions)
  | accept (listener : sockets.listener.Listening) (minted : ListenerMinted listener)
  | closeListener (listener : sockets.listener.Listening) (minted : ListenerMinted listener)
  | abortListener (listener : sockets.listener.Listening) (minted : ListenerMinted listener)
  | setListenerOptions (listener : sockets.listener.Listening) (minted : ListenerMinted listener)
    (options : sockets.tcp.TcpOptions)
  | listen (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (endpoint : sockets.ListenEndpoint)
  | connect (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (remote : addresses.Endpoint) (endpoint :
    sockets.ListenEndpoint)
  | setTcpOptions (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (options : sockets.tcp.TcpOptions)
  | closeTcp (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
  | abortTcp (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
  | takeTcpIcmpError (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
  | takeAbandoned (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
  | tcpSendSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (data : Slice U8)
  | tcpSendRoom (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
  | tcpSendWritten (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (count : Usize)
  | tcpRecvSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (out : Slice U8)
  | tcpConsume (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (count : Usize)
  | tcpStatus (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
  | tcpOptions (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
  | listenerStatus (listener : sockets.listener.Listening) (minted : ListenerMinted listener)
  | listenerOptions (listener : sockets.listener.Listening) (minted : ListenerMinted listener)
  | tcpPeek (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (max : Usize)
  | tcpPeekSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (out : Slice U8)
  | addUdp (buffers : sockets.layout.UdpBuffers)
  | removeUdp (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
  | closeUdp (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
  | bindUdp (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (endpoint : sockets.ListenEndpoint)
  | setUdpOptions (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (options : sockets.udp.UdpOptions)
    (made : MadeByNew options.ip_options)
  | takeUdpError (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
  | permitBootstrap (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
  | endBootstrap (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
  | udpSendSlice (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (data : Slice U8) (to_ :
    sockets.udp.UdpTo)
  | udpSendRoom (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (len : Usize) (to_ :
    sockets.udp.UdpTo)
  | udpSendWritten (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
  | giveUpUdpRoom (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
  | udpRecv (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
  | udpRecvSlice (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (out : Slice U8)
  | udpStatus (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
  | udpOptions (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
  | udpPeek (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
  | udpPeekOptions (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
  | udpPeekSlice (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (out : Slice U8)

/-- The native call of `ask` returns at `before`. -/
def PublicAsk.Returns {p : PublicProfile} (before : p.State) : PublicAsk p → Prop
  | .poll timestamp =>
    ∃ (answer : iface.PollResult) (next : p.State), iface.InterfaceOf.poll p.link.mem p.ip.mem p.driver p.tcp p.udp
      before.ifaceState timestamp before.dev before.sockets = ok (answer, next.toTuple)
  | .pollIngressSingle timestamp =>
    ∃ (answer : iface.PollIngressSingleResult) (next : p.State), iface.ingress.InterfaceOf.poll_ingress_single
      p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets = ok (answer, next.toTuple)
  | .pollEgress timestamp =>
    ∃ (answer : iface.PollResult) (next : p.State), iface.egress.InterfaceOf.poll_egress p.link.mem p.ip.mem p.driver p.tcp p.udp
      before.ifaceState timestamp before.dev before.sockets = ok (answer, next.toTuple)
  | .pollAt timestamp =>
    ∃ answer : Option fictionet_core.Time, iface.InterfaceOf.poll_at p.link.mem p.ip.mem p.tcp p.udp before.ifaceState
      timestamp before.sockets = ok answer
  | .pollDelay timestamp =>
    ∃ answer : Option core.time.Duration, iface.InterfaceOf.poll_delay p.link.mem p.ip.mem p.tcp p.udp
      before.ifaceState timestamp before.sockets = ok answer
  | .setIpAddrs cidrs =>
    ∃ (answer : Bool) (next : p.Iface) (told : p.Sockets),
      iface.InterfaceOf.set_ip_addrs p.link.mem p.ip.mem p.tcp p.udp before.ifaceState cidrs before.sockets = ok (answer, next, told)
  | .setRoutes routes =>
    ∃ (answer : Bool) (next : p.Iface), iface.InterfaceOf.set_routes p.link.mem p.ip.mem before.ifaceState routes = ok (answer, next)
  | .applyRoutes =>
    ∃ (next : p.Iface) (told : p.Sockets),
      iface.InterfaceOf.apply_routes p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets = ok (next, told)
  | .setAnyIp on =>
    ∃ (next : p.Iface) (told : p.Sockets),
      iface.InterfaceOf.set_any_ip p.link.mem p.ip.mem p.tcp p.udp before.ifaceState on before.sockets = ok (next, told)
  | .joinGroup4 group =>
    ∃ (answer : Bool) (next : p.Iface), iface.settings.InterfaceOf.join_group4 p.link.mem p.ip.mem before.ifaceState group = ok (answer,
      next)
  | .joinGroup6 group =>
    ∃ (answer : Bool) (next : p.Iface), iface.settings.InterfaceOf.join_group6 p.link.mem p.ip.mem before.ifaceState group = ok (answer,
      next)
  | .leaveGroup4 group =>
    ∃ (answer : Bool) (next : p.Iface), iface.settings.InterfaceOf.leave_group4 p.link.mem p.ip.mem before.ifaceState group = ok (answer,
      next)
  | .leaveGroup6 group =>
    ∃ (answer : Bool) (next : p.Iface), iface.settings.InterfaceOf.leave_group6 p.link.mem p.ip.mem before.ifaceState group = ok (answer,
      next)
  | .setReceiveLimit limit =>
    ∃ (next : p.Iface), iface.settings.InterfaceOf.set_receive_limit p.link.mem p.ip.mem before.ifaceState limit = ok next
  | .setReassemblyTimeout timeout =>
    ∃ (answer : Bool) (next : p.Iface), iface.settings.InterfaceOf.set_reassembly_timeout p.link.mem p.ip.mem before.ifaceState timeout =
      ok (answer, next)
  | .setHardwareAddr address =>
    ∃ (answer : Bool) (next : p.Iface), iface.settings.InterfaceOf.set_hardware_addr p.link.mem p.ip.mem before.ifaceState address = ok
      (answer, next)
  | .learnNeighbour4 address link =>
    ∃ (next : p.Iface) (told : p.Sockets),
      iface.settings.InterfaceOf.learn_neighbour4 p.link.mem p.ip.mem p.tcp p.udp before.ifaceState
        before.sockets address link = ok (next, told)
  | .sourceFor remote =>
    ∃ (answer : Option fictionet_core.addresses.Address), iface.settings.InterfaceOf.source_for p.link.mem p.ip.mem before.ifaceState remote = ok answer
  | .readNow =>
    ∃ (answer : fictionet_core.Time), iface.InterfaceOf.impl.now p.link.mem p.ip.mem before.ifaceState = ok answer
  | .readAddressing =>
    ∃ (answer : iface.Addressing), iface.InterfaceOf.addressing p.link.mem p.ip.mem before.ifaceState = ok answer
  | .readIpAddrs =>
    ∃ (answer : Slice fictionet_core.addresses.Cidr), iface.InterfaceOf.ip_addrs p.link.mem p.ip.mem before.ifaceState = ok answer
  | .readRoutes =>
    ∃ (answer : Slice fictionet_layer_ip.given.GivenRoute), iface.InterfaceOf.routes p.link.mem p.ip.mem before.ifaceState = ok answer
  | .readHardwareAddr =>
    ∃ (answer : Option (Std.Array U8 6#usize)), iface.settings.InterfaceOf.hardware_addr p.link.mem p.ip.mem before.ifaceState = ok answer
  | .readMedium =>
    ∃ (answer : fictionet_layer_link.Medium), iface.settings.InterfaceOf.medium p.link.mem p.ip.mem before.ifaceState = ok answer
  | .readReceiveLimit =>
    ∃ (answer : Usize), iface.settings.InterfaceOf.receive_limit p.link.mem p.ip.mem before.ifaceState = ok answer
  | .readReassemblyTimeout =>
    ∃ (answer : core.time.Duration), iface.settings.InterfaceOf.reassembly_timeout p.link.mem p.ip.mem before.ifaceState = ok answer
  | .readAnyIp =>
    ∃ (answer : Bool), iface.settings.InterfaceOf.any_ip p.link.mem p.ip.mem before.ifaceState = ok answer
  | .hasGroup4 group =>
    ∃ (answer : Bool), iface.settings.InterfaceOf.has_group4 p.link.mem p.ip.mem before.ifaceState group = ok answer
  | .hasGroup6 group =>
    ∃ (answer : Bool), iface.settings.InterfaceOf.has_group6 p.link.mem p.ip.mem before.ifaceState group = ok answer
  | .udpMaxSizes source remote tos =>
    ∃ (answer : Usize × Usize), iface.settings.InterfaceOf.udp_max_sizes p.link.mem p.ip.mem before.ifaceState source remote tos = ok answer
  | .addTcp buffers =>
    ∃ (answer : core.result.Result sockets.TcpHandle sockets.Full) (next : p.Sockets),
      sockets.SocketSet.add_tcp p.tcp p.udp before.sockets buffers = ok (answer, next)
  | .removeTcp handle _ =>
    ∃ (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.Sockets), sockets.SocketSet.remove_tcp
      p.tcp p.udp before.sockets handle = ok (answer, next)
  | .releaseTcp handle _ =>
    ∃ (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.Sockets),
      sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok (answer, next)
  | .openListener «local» backlog buffers options =>
    ∃ (answer : core.result.Result sockets.listener.Listening sockets.listener.OpenError) (next : p.Sockets),
      sockets.listener.SocketSet.listen p.tcp p.udp before.sockets «local» backlog buffers options = ok (answer, next)
  | .closeListener listener _ =>
    ∃ (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.Sockets),
      sockets.listener.SocketSet.close_listener p.tcp p.udp before.sockets listener = ok (answer, next)
  | .abortListener listener _ =>
    ∃ (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.Sockets),
      sockets.listener.SocketSet.abort_listener p.tcp p.udp before.sockets listener = ok (answer, next)
  | .setListenerOptions listener _ options =>
    ∃ (answer : core.result.Result Unit sockets.tcp.OptionsError) (next : p.TcpTable)
      (kept : sockets.listener.Listening), sockets.calls.TcpCallsMutATcpSockets.set_listener_options p.tcp
      before.sockets.tcp listener options = ok (answer, next, kept)
  | .listenerStatus listener _ =>
    ∃ (answer : core.result.Result (Option sockets.tcp.TcpStatus) sockets.InvalidHandle),
      sockets.listener.TcpSockets.listener_status p.tcp before.sockets.tcp listener = ok answer
  | .listenerOptions listener _ =>
    ∃ (answer : core.result.Result sockets.tcp.TcpOptions sockets.InvalidHandle),
      sockets.listener.TcpSockets.listener_options p.tcp before.sockets.tcp listener = ok answer
  | .accept listener _ =>
    ∃ (answer : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError) (next : p.Sockets)
      (kept : sockets.listener.Listening),
      sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener = ok (answer, next, kept)
  | .listen handle _ endpoint =>
    ∃ (answer : core.result.Result Unit sockets.tcp.ListenError) (next : p.TcpTable),
      sockets.calls.TcpCallsMutATcpSockets.listen p.tcp before.sockets.tcp handle endpoint = ok (answer, next)
  | .connect handle _ remote endpoint =>
    ∃ (answer : core.result.Result Unit sockets.tcp.ConnectError) (next : p.TcpTable) (nextIface : p.Iface),
      sockets.calls.TcpCallsMutATcpSockets.connect p.tcp p.link.mem p.ip.mem before.sockets.tcp handle before.ifaceState remote endpoint =
        ok (answer, next, nextIface)
  | .setTcpOptions handle _ options =>
    ∃ (answer : core.result.Result Unit sockets.tcp.OptionsError) (next : p.TcpTable),
      sockets.calls.TcpCallsMutATcpSockets.set_options p.tcp before.sockets.tcp handle options = ok (answer, next)
  | .closeTcp handle _ =>
    ∃ (answer : core.result.Result Unit sockets.tcp.CloseError) (next : p.TcpTable),
      sockets.calls.TcpCallsMutATcpSockets.close p.tcp before.sockets.tcp handle = ok (answer, next)
  | .abortTcp handle _ =>
    ∃ (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.TcpTable),
      sockets.calls.TcpCallsMutATcpSockets.abort p.tcp before.sockets.tcp handle = ok (answer, next)
  | .takeTcpIcmpError handle _ =>
    ∃ (answer : core.result.Result (Option fictionet_interface_datagrams.IcmpMessage) sockets.InvalidHandle)
      (next : p.TcpTable), sockets.calls.TcpCallsMutATcpSockets.take_icmp_error p.tcp before.sockets.tcp handle = ok
      (answer, next)
  | .takeAbandoned handle _ =>
    ∃ (answer : core.result.Result U64 sockets.InvalidHandle) (next : p.TcpTable),
      sockets.calls.TcpCallsMutATcpSockets.take_abandoned p.tcp before.sockets.tcp handle = ok (answer, next)
  | .tcpSendSlice handle _ data =>
    ∃ (answer : core.result.Result Usize sockets.tcp.SendError) (next : p.TcpTable),
      sockets.calls.TcpCallsMutATcpSockets.send_slice p.tcp before.sockets.tcp handle data = ok (answer, next)
  | .tcpSendRoom handle _ =>
    ∃ (answer : core.result.Result (Slice U8) sockets.tcp.SendError) (back : core.result.Result (Slice U8)
      sockets.tcp.SendError → p.TcpTable), sockets.calls.TcpCallsMutATcpSockets.send_room p.tcp before.sockets.tcp
      handle = ok (answer, back)
  | .tcpSendWritten handle _ count =>
    ∃ (answer : core.result.Result Unit sockets.tcp.SendError) (next : p.TcpTable),
      sockets.calls.TcpCallsMutATcpSockets.send_written p.tcp before.sockets.tcp handle count = ok (answer, next)
  | .tcpRecvSlice handle _ out =>
    ∃ (answer : core.result.Result Usize sockets.tcp.RecvError) (next : p.TcpTable) (filled : Slice U8),
      sockets.calls.TcpCallsMutATcpSockets.recv_slice p.tcp before.sockets.tcp handle out = ok (answer, next, filled)
  | .tcpConsume handle _ count =>
    ∃ (answer : core.result.Result Unit sockets.tcp.RecvError) (next : p.TcpTable),
      sockets.calls.TcpCallsMutATcpSockets.consume p.tcp before.sockets.tcp handle count = ok (answer, next)
  | .tcpStatus handle _ =>
    ∃ (answer : core.result.Result sockets.tcp.TcpStatus sockets.InvalidHandle), sockets.tcp.TcpSockets.status
      p.tcp before.sockets.tcp handle = ok answer
  | .tcpOptions handle _ =>
    ∃ (answer : core.result.Result sockets.tcp.TcpOptions sockets.InvalidHandle),
      sockets.tcp.TcpSockets.options p.tcp before.sockets.tcp handle = ok answer
  | .tcpPeek handle _ max =>
    ∃ (answer : core.result.Result (Slice U8) sockets.tcp.RecvError), sockets.tcp_data.TcpSockets.peek p.tcp
      before.sockets.tcp handle max = ok answer
  | .tcpPeekSlice handle _ out =>
    ∃ (answer : core.result.Result Usize sockets.tcp.RecvError) (next : p.TcpTable) (filled : Slice U8),
      sockets.calls.TcpCallsMutATcpSockets.peek_slice p.tcp before.sockets.tcp handle out = ok (answer, next, filled)
  | .addUdp buffers =>
    ∃ (answer : core.result.Result sockets.UdpHandle sockets.Full) (next : p.Sockets),
      sockets.SocketSet.add_udp p.tcp p.udp before.sockets buffers = ok (answer, next)
  | .removeUdp handle _ =>
    ∃ (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.Sockets), sockets.SocketSet.remove_udp
      p.tcp p.udp before.sockets handle = ok (answer, next)
  | .closeUdp handle _ =>
    ∃ (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.UdpTable),
      sockets.calls.UdpCallsMutAUdpSockets.close p.udp before.sockets.udp handle = ok (answer, next)
  | .bindUdp handle _ endpoint =>
    ∃ (answer : core.result.Result Unit sockets.udp.BindError) (next : p.Sockets),
      iface.InterfaceOf.bind_udp p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets handle endpoint = ok (answer, next)
  | .setUdpOptions handle _ options _ =>
    ∃ (answer : core.result.Result Unit sockets.udp.UdpOptionsError) (next : p.UdpTable),
      sockets.calls.UdpCallsMutAUdpSockets.set_options p.udp before.sockets.udp handle options = ok (answer, next)
  | .takeUdpError handle _ =>
    ∃ (answer : core.result.Result (Option sockets.udp.UdpError) sockets.InvalidHandle)
      (next : p.UdpTable), sockets.calls.UdpCallsMutAUdpSockets.take_error p.udp before.sockets.udp handle = ok
      (answer, next)
  | .permitBootstrap handle _ =>
    ∃ (answer : core.result.Result Unit sockets.udp.BootstrapError) (next : p.Sockets),
      sockets.SocketSet.permit_ipv4_bootstrap p.tcp p.udp before.sockets handle = ok (answer, next)
  | .endBootstrap handle _ =>
    ∃ (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.Sockets),
      sockets.SocketSet.end_ipv4_bootstrap p.tcp p.udp before.sockets handle = ok (answer, next)
  | .udpSendSlice handle _ data to_ =>
    ∃ (answer : core.result.Result Unit sockets.udp.UdpSendError) (next : p.UdpTable),
      sockets.calls.UdpCallsMutAUdpSockets.send_slice p.udp p.link.mem p.ip.mem before.sockets.udp before.ifaceState handle data to_ = ok (answer, next)
  | .udpSendRoom handle _ len to_ =>
    ∃ (answer : core.result.Result (Slice U8) sockets.udp.UdpSendError) (back : core.result.Result (Slice U8)
      sockets.udp.UdpSendError → p.UdpTable), sockets.calls.UdpCallsMutAUdpSockets.send_room p.udp p.link.mem p.ip.mem before.sockets.udp before.ifaceState
      handle len to_ = ok (answer, back)
  | .udpSendWritten handle _ =>
    ∃ (answer : core.result.Result Unit sockets.udp.UdpSendError) (next : p.UdpTable),
      sockets.calls.UdpCallsMutAUdpSockets.send_written p.udp p.link.mem p.ip.mem before.sockets.udp before.ifaceState handle = ok (answer, next)
  | .giveUpUdpRoom handle _ =>
    ∃ (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.UdpTable),
      sockets.calls.UdpCallsMutAUdpSockets.give_up_room p.udp before.sockets.udp handle = ok (answer, next)
  | .udpRecv handle _ =>
    ∃ (answer : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError) (next :
      p.UdpTable), sockets.calls.UdpCallsMutAUdpSockets.recv p.udp before.sockets.udp handle = ok (answer, next)
  | .udpRecvSlice handle _ out =>
    ∃ (answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError) (next : p.UdpTable)
      (filled : Slice U8), sockets.calls.UdpCallsMutAUdpSockets.recv_slice p.udp before.sockets.udp handle out = ok
      (answer, next, filled)
  | .udpStatus handle _ =>
    ∃ (answer : core.result.Result sockets.udp.UdpStatus sockets.InvalidHandle),
      sockets.udp_calls.UdpSockets.status p.udp before.sockets.udp handle = ok answer
  | .udpOptions handle _ =>
    ∃ (answer : core.result.Result sockets.udp.UdpOptions sockets.InvalidHandle),
      sockets.udp_calls.UdpSockets.options p.udp before.sockets.udp handle = ok answer
  | .udpPeek handle _ =>
    ∃ (answer : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError),
      sockets.udp_calls.UdpSockets.peek p.udp before.sockets.udp handle = ok answer
  | .udpPeekOptions handle _ =>
    ∃ (answer : core.result.Result (Slice U8) sockets.udp.UdpRecvError),
      sockets.udp_calls.UdpSockets.peek_options p.udp before.sockets.udp handle = ok answer
  | .udpPeekSlice handle _ out =>
    ∃ (answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError) (filled : Slice U8),
      sockets.udp_calls.UdpSockets.peek_slice p.udp before.sockets.udp handle out = ok (answer, filled)

end StackGlue.Poll
