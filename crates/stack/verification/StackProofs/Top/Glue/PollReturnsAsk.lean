import StackProofs.Acceptance.PublicCall
import StackProofs.Top.Glue.PollEgressState

/-! # That a public call returns

`PublicAsk p` is what a caller hands to one of the 72 calls: the constructor of `PublicCall` with
its arguments and without its answer. `ask.Returns before` says that the native call, run on these
arguments at the state `before`, returns. `PublicAsk.Returns.call` reads it back as a `PublicCall`
with exactly this ask, so no call of the trace is left out and none is another one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- What a caller hands to a public call. -/
inductive PublicAsk (p : PublicProfile) : Type where
  | poll (timestamp : time.Instant)
  | pollIngressSingle (timestamp : time.Instant)
  | pollEgress (timestamp : time.Instant)
  | pollMaintenance (timestamp : time.Instant)
  | syncSockets
  | pollAt (timestamp : time.Instant)
  | pollDelay (timestamp : time.Instant)
  | setIpAddrs (cidrs : Slice fictionet_layer_ip.given.GivenCidr)
  | setRoutes (routes : Slice fictionet_layer_ip.given.GivenRoute)
  | setAnyIp (on : Bool)
  | joinGroup4 (group : U32)
  | joinGroup6 (group : U128)
  | leaveGroup4 (group : U32)
  | leaveGroup6 (group : U128)
  | setReceiveLimit (limit : Usize)
  | setReassemblyTimeout (timeout : time.Duration)
  | setHardwareAddr (address : Option (Std.Array U8 6#usize))
  | learnNeighbour4 (address : U32) (link : Std.Array U8 6#usize)
  | drawPort
  | sourceFor (remote : fictionet_core.addresses.Address)
  | directedBroadcast (remote : U32)
  | deviceIpMtu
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
  | addTcp
  | removeTcp (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
  | releaseTcp (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
  | accept (listener : sockets.listener.Listening) (minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64)
  | listen (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (endpoint : sockets.ListenEndpoint)
  | connect (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (remote : sockets.Endpoint) (endpoint :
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
  | tcpReadable (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
  | tcpPeek (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (max : Usize)
  | tcpPeekSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (out : Slice U8)
  | addUdp
  | removeUdp (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
  | closeUdp (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
  | bindUdp (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (endpoint : sockets.ListenEndpoint)
  | setUdpOptions (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (options : sockets.udp.UdpOptions)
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
    ∃ (answer : iface.PollResult) (next : p.State), iface.InterfaceOf.poll p.driver p.tcp p.udp
      before.ifaceState timestamp before.dev before.sockets = ok (answer, next.toTuple)
  | .pollIngressSingle timestamp =>
    ∃ (answer : iface.PollIngressSingleResult) (next : p.State), iface.ingress.InterfaceOf.poll_ingress_single
      p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets = ok (answer, next.toTuple)
  | .pollEgress timestamp =>
    ∃ (answer : iface.PollResult) (next : p.State), iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp
      before.ifaceState timestamp before.dev before.sockets = ok (answer, next.toTuple)
  | .pollMaintenance timestamp =>
    ∃ (next : p.Iface) (nextSockets : p.Sockets), iface.InterfaceOf.poll_maintenance p.tcp p.udp
      before.ifaceState timestamp before.sockets = ok (next, nextSockets)
  | .syncSockets =>
    ∃ (next : p.Sockets), iface.InterfaceOf.sync_sockets p.tcp p.udp before.ifaceState before.sockets = ok next
  | .pollAt timestamp =>
    ∃ (answer : Option time.Instant) (next : p.Iface), iface.InterfaceOf.poll_at p.tcp p.udp before.ifaceState
      timestamp before.sockets = ok (answer, next)
  | .pollDelay timestamp =>
    ∃ (answer : Option time.Duration) (next : p.Iface), iface.InterfaceOf.poll_delay p.tcp p.udp
      before.ifaceState timestamp before.sockets = ok (answer, next)
  | .setIpAddrs cidrs =>
    ∃ (answer : Bool) (next : p.Iface) (told : p.Sockets),
      iface.InterfaceOf.set_ip_addrs p.tcp p.udp before.ifaceState cidrs before.sockets = ok (answer, next, told)
  | .setRoutes routes =>
    ∃ (answer : Bool) (next : p.Iface), iface.InterfaceOf.set_routes before.ifaceState routes = ok (answer, next)
  | .setAnyIp on =>
    ∃ (next : p.Iface) (told : p.Sockets),
      iface.InterfaceOf.set_any_ip p.tcp p.udp before.ifaceState on before.sockets = ok (next, told)
  | .joinGroup4 group =>
    ∃ (answer : Bool) (next : Stack p.R p.MB), Stack.join_group4 before.ifaceState.stack group = ok (answer,
      next)
  | .joinGroup6 group =>
    ∃ (answer : Bool) (next : Stack p.R p.MB), Stack.join_group6 before.ifaceState.stack group = ok (answer,
      next)
  | .leaveGroup4 group =>
    ∃ (answer : Bool) (next : Stack p.R p.MB), Stack.leave_group4 before.ifaceState.stack group = ok (answer,
      next)
  | .leaveGroup6 group =>
    ∃ (answer : Bool) (next : Stack p.R p.MB), Stack.leave_group6 before.ifaceState.stack group = ok (answer,
      next)
  | .setReceiveLimit limit =>
    ∃ (next : Stack p.R p.MB), Stack.set_receive_limit before.ifaceState.stack limit = ok next
  | .setReassemblyTimeout timeout =>
    ∃ (answer : Bool) (next : Stack p.R p.MB), Stack.set_reassembly_timeout before.ifaceState.stack timeout =
      ok (answer, next)
  | .setHardwareAddr address =>
    ∃ (answer : Bool) (next : Stack p.R p.MB), Stack.set_hardware_addr before.ifaceState.stack address = ok
      (answer, next)
  | .learnNeighbour4 address link =>
    ∃ (next : Stack p.R p.MB) (told : p.Sockets),
      Stack.learn_neighbour4 (sockets.SocketSet.Insts.Fictionet_stackUpper p.tcp p.udp) before.ifaceState.stack
        before.sockets address link = ok (next, told)
  | .drawPort =>
    ∃ (answer : U16) (next : iface.context.Context), iface.context.Context.draw_port before.ifaceState.cx = ok
      (answer, next)
  | .sourceFor remote =>
    ∃ (answer : Option fictionet_core.addresses.Address), Stack.source_for before.ifaceState.stack remote = ok answer
  | .directedBroadcast remote =>
    ∃ (answer : Bool), iface.context.Context.directed_broadcast before.ifaceState.cx remote = ok answer
  | .deviceIpMtu =>
    ∃ (answer : U32), iface.context.Context.impl.device_ip_mtu before.ifaceState.cx = ok answer
  | .readNow =>
    ∃ (answer : time.Instant), iface.InterfaceOf.impl.now before.ifaceState = ok answer
  | .readAddressing =>
    ∃ (answer : iface.Addressing), iface.InterfaceOf.addressing before.ifaceState = ok answer
  | .readIpAddrs =>
    ∃ (answer : Slice fictionet_layer_ip.given.GivenCidr), iface.InterfaceOf.ip_addrs before.ifaceState = ok answer
  | .readRoutes =>
    ∃ (answer : Slice fictionet_layer_ip.given.GivenRoute), iface.InterfaceOf.routes before.ifaceState = ok answer
  | .readHardwareAddr =>
    ∃ (answer : Option (Std.Array U8 6#usize)), Stack.hardware_addr before.ifaceState.stack = ok answer
  | .readMedium =>
    ∃ (answer : fictionet_layer_link.Medium), Stack.medium before.ifaceState.stack = ok answer
  | .readReceiveLimit =>
    ∃ (answer : Usize), Stack.receive_limit before.ifaceState.stack = ok answer
  | .readReassemblyTimeout =>
    ∃ (answer : time.Duration), Stack.reassembly_timeout before.ifaceState.stack = ok answer
  | .readAnyIp =>
    ∃ (answer : Bool), Stack.any_ip before.ifaceState.stack = ok answer
  | .hasGroup4 group =>
    ∃ (answer : Bool), Stack.has_group4 before.ifaceState.stack group = ok answer
  | .hasGroup6 group =>
    ∃ (answer : Bool), Stack.has_group6 before.ifaceState.stack group = ok answer
  | .udpMaxSizes source remote tos =>
    ∃ (answer : Usize × Usize), Stack.udp_max_sizes before.ifaceState.stack source remote tos = ok answer
  | .addTcp =>
    ∃ (answer : core.result.Result sockets.TcpHandle sockets.Full) (next : p.Sockets),
      sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (answer, next)
  | .removeTcp handle _ =>
    ∃ (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.Sockets), sockets.SocketSet.remove_tcp
      p.tcp p.udp before.sockets handle = ok (answer, next)
  | .releaseTcp handle _ =>
    ∃ (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.Sockets),
      sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok (answer, next)
  | .accept listener _ =>
    ∃ (answer : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError) (next : p.Sockets)
      (kept : sockets.listener.Listening),
      sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener = ok (answer, next, kept)
  | .listen handle _ endpoint =>
    ∃ (answer : core.result.Result Unit sockets.tcp.ListenError) (next : p.TcpTable),
      sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp handle endpoint = ok (answer, next)
  | .connect handle _ remote endpoint =>
    ∃ (answer : core.result.Result Unit sockets.tcp.ConnectError) (next : p.TcpTable) (context :
      iface.context.Context), sockets.tcp_calls.TcpSockets.connect p.tcp before.sockets.tcp handle
      before.ifaceState.cx before.ifaceState.stack remote endpoint = ok (answer, next, context)
  | .setTcpOptions handle _ options =>
    ∃ (answer : core.result.Result Unit sockets.tcp.OptionsError) (next : p.TcpTable),
      sockets.tcp.TcpSockets.set_options p.tcp before.sockets.tcp handle options = ok (answer, next)
  | .closeTcp handle _ =>
    ∃ (answer : core.result.Result Unit sockets.tcp.CloseError) (next : p.TcpTable),
      sockets.tcp_calls.TcpSockets.close p.tcp before.sockets.tcp handle = ok (answer, next)
  | .abortTcp handle _ =>
    ∃ (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.TcpTable),
      sockets.tcp_calls.TcpSockets.abort p.tcp before.sockets.tcp handle = ok (answer, next)
  | .takeTcpIcmpError handle _ =>
    ∃ (answer : core.result.Result (Option fictionet_interface_datagrams.IcmpMessage) sockets.InvalidHandle)
      (next : p.TcpTable), sockets.tcp_calls.TcpSockets.take_icmp_error p.tcp before.sockets.tcp handle = ok
      (answer, next)
  | .takeAbandoned handle _ =>
    ∃ (answer : core.result.Result U64 sockets.InvalidHandle) (next : p.TcpTable),
      sockets.tcp_calls.TcpSockets.take_abandoned p.tcp before.sockets.tcp handle = ok (answer, next)
  | .tcpSendSlice handle _ data =>
    ∃ (answer : core.result.Result Usize sockets.tcp.SendError) (next : p.TcpTable),
      sockets.tcp_data.TcpSockets.send_slice p.tcp before.sockets.tcp handle data = ok (answer, next)
  | .tcpSendRoom handle _ =>
    ∃ (answer : core.result.Result (Slice U8) sockets.tcp.SendError) (back : core.result.Result (Slice U8)
      sockets.tcp.SendError → p.TcpTable), sockets.tcp_data.TcpSockets.send_room p.tcp before.sockets.tcp
      handle = ok (answer, back)
  | .tcpSendWritten handle _ count =>
    ∃ (answer : core.result.Result Unit sockets.tcp.SendError) (next : p.TcpTable),
      sockets.tcp_data.TcpSockets.send_written p.tcp before.sockets.tcp handle count = ok (answer, next)
  | .tcpRecvSlice handle _ out =>
    ∃ (answer : core.result.Result Usize sockets.tcp.RecvError) (next : p.TcpTable) (filled : Slice U8),
      sockets.tcp_data.TcpSockets.recv_slice p.tcp before.sockets.tcp handle out = ok (answer, next, filled)
  | .tcpConsume handle _ count =>
    ∃ (answer : core.result.Result Unit sockets.tcp.RecvError) (next : p.TcpTable),
      sockets.tcp_data.TcpSockets.consume p.tcp before.sockets.tcp handle count = ok (answer, next)
  | .tcpStatus handle _ =>
    ∃ (answer : core.result.Result sockets.tcp.TcpStatus sockets.InvalidHandle), sockets.tcp.TcpSockets.status
      p.tcp before.sockets.tcp handle = ok answer
  | .tcpOptions handle _ =>
    ∃ (answer : core.result.Result sockets.tcp.TcpOptions sockets.InvalidHandle),
      sockets.tcp.TcpSockets.options p.tcp before.sockets.tcp handle = ok answer
  | .tcpReadable handle _ =>
    ∃ (answer : core.result.Result (Slice U8) sockets.tcp.RecvError), sockets.tcp_data.TcpSockets.readable
      p.tcp before.sockets.tcp handle = ok answer
  | .tcpPeek handle _ max =>
    ∃ (answer : core.result.Result (Slice U8) sockets.tcp.RecvError), sockets.tcp_data.TcpSockets.peek p.tcp
      before.sockets.tcp handle max = ok answer
  | .tcpPeekSlice handle _ out =>
    ∃ (answer : core.result.Result Usize sockets.tcp.RecvError) (next : p.TcpTable) (filled : Slice U8),
      sockets.tcp_data.TcpSockets.peek_slice p.tcp before.sockets.tcp handle out = ok (answer, next, filled)
  | .addUdp =>
    ∃ (answer : core.result.Result sockets.UdpHandle sockets.Full) (next : p.Sockets),
      sockets.SocketSet.add_udp p.tcp p.udp before.sockets = ok (answer, next)
  | .removeUdp handle _ =>
    ∃ (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.Sockets), sockets.SocketSet.remove_udp
      p.tcp p.udp before.sockets handle = ok (answer, next)
  | .closeUdp handle _ =>
    ∃ (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.UdpTable),
      sockets.udp_calls.UdpSockets.close p.udp before.sockets.udp handle = ok (answer, next)
  | .bindUdp handle _ endpoint =>
    ∃ (answer : core.result.Result Unit sockets.udp.BindError) (next : p.Sockets),
      iface.InterfaceOf.bind_udp p.tcp p.udp before.ifaceState before.sockets handle endpoint = ok (answer, next)
  | .setUdpOptions handle _ options =>
    ∃ (answer : core.result.Result Unit sockets.udp.UdpOptionsError) (next : p.UdpTable),
      sockets.udp_calls.UdpSockets.set_options p.udp before.sockets.udp handle options = ok (answer, next)
  | .takeUdpError handle _ =>
    ∃ (answer : core.result.Result (Option sockets.udp.UdpError) sockets.InvalidHandle)
      (next : p.UdpTable), sockets.udp_calls.UdpSockets.take_error p.udp before.sockets.udp handle = ok
      (answer, next)
  | .permitBootstrap handle _ =>
    ∃ (answer : core.result.Result Unit sockets.udp.BootstrapError) (next : p.Sockets),
      sockets.SocketSet.permit_ipv4_bootstrap p.tcp p.udp before.sockets handle = ok (answer, next)
  | .endBootstrap handle _ =>
    ∃ (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.Sockets),
      sockets.SocketSet.end_ipv4_bootstrap p.tcp p.udp before.sockets handle = ok (answer, next)
  | .udpSendSlice handle _ data to_ =>
    ∃ (answer : core.result.Result Unit sockets.udp.UdpSendError) (next : p.UdpTable),
      sockets.udp_calls.UdpSockets.send_slice p.udp before.sockets.udp before.ifaceState.stack handle data to_ = ok (answer, next)
  | .udpSendRoom handle _ len to_ =>
    ∃ (answer : core.result.Result (Slice U8) sockets.udp.UdpSendError) (back : core.result.Result (Slice U8)
      sockets.udp.UdpSendError → p.UdpTable), sockets.udp_calls.UdpSockets.send_room p.udp before.sockets.udp before.ifaceState.stack
      handle len to_ = ok (answer, back)
  | .udpSendWritten handle _ =>
    ∃ (answer : core.result.Result Unit sockets.udp.UdpSendError) (next : p.UdpTable),
      sockets.udp_calls.UdpSockets.send_written p.udp before.sockets.udp before.ifaceState.stack handle = ok (answer, next)
  | .giveUpUdpRoom handle _ =>
    ∃ (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.UdpTable),
      sockets.udp_calls.UdpSockets.give_up_room p.udp before.sockets.udp handle = ok (answer, next)
  | .udpRecv handle _ =>
    ∃ (answer : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError) (next :
      p.UdpTable), sockets.udp_calls.UdpSockets.recv p.udp before.sockets.udp handle = ok (answer, next)
  | .udpRecvSlice handle _ out =>
    ∃ (answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError) (next : p.UdpTable)
      (filled : Slice U8), sockets.udp_calls.UdpSockets.recv_slice p.udp before.sockets.udp handle out = ok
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

/-- What the caller handed to a call. -/
def PublicCall.ask {p : PublicProfile} {before after : p.State} : PublicCall p before after → PublicAsk p
  | .poll timestamp _ _ _ => .poll timestamp
  | .pollIngressSingle timestamp _ _ _ => .pollIngressSingle timestamp
  | .pollEgress timestamp _ _ _ => .pollEgress timestamp
  | .pollMaintenance timestamp _ _ _ => .pollMaintenance timestamp
  | .syncSockets _ _ => .syncSockets
  | .pollAt timestamp _ _ _ => .pollAt timestamp
  | .pollDelay timestamp _ _ _ => .pollDelay timestamp
  | .setIpAddrs cidrs _ _ _ _ => .setIpAddrs cidrs
  | .setRoutes routes _ _ _ => .setRoutes routes
  | .setAnyIp on _ _ _ => .setAnyIp on
  | .joinGroup4 group _ _ _ => .joinGroup4 group
  | .joinGroup6 group _ _ _ => .joinGroup6 group
  | .leaveGroup4 group _ _ _ => .leaveGroup4 group
  | .leaveGroup6 group _ _ _ => .leaveGroup6 group
  | .setReceiveLimit limit _ _ => .setReceiveLimit limit
  | .setReassemblyTimeout timeout _ _ _ => .setReassemblyTimeout timeout
  | .setHardwareAddr address _ _ _ => .setHardwareAddr address
  | .learnNeighbour4 address link _ _ _ => .learnNeighbour4 address link
  | .drawPort _ _ _ => .drawPort
  | .sourceFor remote _ _ => .sourceFor remote
  | .directedBroadcast remote _ _ => .directedBroadcast remote
  | .deviceIpMtu _ _ => .deviceIpMtu
  | .readNow _ _ => .readNow
  | .readAddressing _ _ => .readAddressing
  | .readIpAddrs _ _ => .readIpAddrs
  | .readRoutes _ _ => .readRoutes
  | .readHardwareAddr _ _ => .readHardwareAddr
  | .readMedium _ _ => .readMedium
  | .readReceiveLimit _ _ => .readReceiveLimit
  | .readReassemblyTimeout _ _ => .readReassemblyTimeout
  | .readAnyIp _ _ => .readAnyIp
  | .hasGroup4 group _ _ => .hasGroup4 group
  | .hasGroup6 group _ _ => .hasGroup6 group
  | .udpMaxSizes source remote tos _ _ => .udpMaxSizes source remote tos
  | .addTcp _ _ _ => .addTcp
  | .removeTcp handle minted _ _ _ => .removeTcp handle minted
  | .releaseTcp handle minted _ _ _ => .releaseTcp handle minted
  | .accept listener minted _ _ _ _ => .accept listener minted
  | .listen handle minted endpoint _ _ _ => .listen handle minted endpoint
  | .connect handle minted remote endpoint _ _ _ _ => .connect handle minted remote endpoint
  | .setTcpOptions handle minted options _ _ _ => .setTcpOptions handle minted options
  | .closeTcp handle minted _ _ _ => .closeTcp handle minted
  | .abortTcp handle minted _ _ _ => .abortTcp handle minted
  | .takeTcpIcmpError handle minted _ _ _ => .takeTcpIcmpError handle minted
  | .takeAbandoned handle minted _ _ _ => .takeAbandoned handle minted
  | .tcpSendSlice handle minted data _ _ _ => .tcpSendSlice handle minted data
  | .tcpSendRoom handle minted _ _ _ _ _ => .tcpSendRoom handle minted
  | .tcpSendWritten handle minted count _ _ _ => .tcpSendWritten handle minted count
  | .tcpRecvSlice handle minted out _ _ _ _ => .tcpRecvSlice handle minted out
  | .tcpConsume handle minted count _ _ _ => .tcpConsume handle minted count
  | .tcpStatus handle minted _ _ => .tcpStatus handle minted
  | .tcpOptions handle minted _ _ => .tcpOptions handle minted
  | .tcpReadable handle minted _ _ => .tcpReadable handle minted
  | .tcpPeek handle minted max _ _ => .tcpPeek handle minted max
  | .tcpPeekSlice handle minted out _ _ _ _ => .tcpPeekSlice handle minted out
  | .addUdp _ _ _ => .addUdp
  | .removeUdp handle minted _ _ _ => .removeUdp handle minted
  | .closeUdp handle minted _ _ _ => .closeUdp handle minted
  | .bindUdp handle minted endpoint _ _ _ => .bindUdp handle minted endpoint
  | .setUdpOptions handle minted options _ _ _ => .setUdpOptions handle minted options
  | .takeUdpError handle minted _ _ _ => .takeUdpError handle minted
  | .permitBootstrap handle minted _ _ _ => .permitBootstrap handle minted
  | .endBootstrap handle minted _ _ _ => .endBootstrap handle minted
  | .udpSendSlice handle minted data to_ _ _ _ => .udpSendSlice handle minted data to_
  | .udpSendRoom handle minted len to_ _ _ _ _ _ => .udpSendRoom handle minted len to_
  | .udpSendWritten handle minted _ _ _ => .udpSendWritten handle minted
  | .giveUpUdpRoom handle minted _ _ _ => .giveUpUdpRoom handle minted
  | .udpRecv handle minted _ _ _ => .udpRecv handle minted
  | .udpRecvSlice handle minted out _ _ _ _ => .udpRecvSlice handle minted out
  | .udpStatus handle minted _ _ => .udpStatus handle minted
  | .udpOptions handle minted _ _ => .udpOptions handle minted
  | .udpPeek handle minted _ _ => .udpPeek handle minted
  | .udpPeekOptions handle minted _ _ => .udpPeekOptions handle minted
  | .udpPeekSlice handle minted out _ _ _ => .udpPeekSlice handle minted out

/-- A call that returns is a call of the trace, with the same ask. A caller who was lent octets may
leave them as they were. -/
theorem PublicAsk.Returns.call {p : PublicProfile} {before : p.State} {ask : PublicAsk p}
    (returns : ask.Returns before) : ∃ (after : p.State) (call : PublicCall p before after), call.ask = ask := by
  cases ask
  case poll timestamp =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .poll timestamp answer next ran, rfl⟩
  case pollIngressSingle timestamp =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .pollIngressSingle timestamp answer next ran, rfl⟩
  case pollEgress timestamp =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .pollEgress timestamp answer next ran, rfl⟩
  case pollMaintenance timestamp =>
    obtain ⟨next, nextSockets, ran⟩ := returns
    exact ⟨_, .pollMaintenance timestamp next nextSockets ran, rfl⟩
  case syncSockets =>
    obtain ⟨next, ran⟩ := returns
    exact ⟨_, .syncSockets next ran, rfl⟩
  case pollAt timestamp =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .pollAt timestamp answer next ran, rfl⟩
  case pollDelay timestamp =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .pollDelay timestamp answer next ran, rfl⟩
  case setIpAddrs cidrs =>
    obtain ⟨answer, next, told, ran⟩ := returns
    exact ⟨_, .setIpAddrs cidrs answer next told ran, rfl⟩
  case setRoutes routes =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .setRoutes routes answer next ran, rfl⟩
  case setAnyIp on =>
    obtain ⟨next, told, ran⟩ := returns
    exact ⟨_, .setAnyIp on next told ran, rfl⟩
  case joinGroup4 group =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .joinGroup4 group answer next ran, rfl⟩
  case joinGroup6 group =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .joinGroup6 group answer next ran, rfl⟩
  case leaveGroup4 group =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .leaveGroup4 group answer next ran, rfl⟩
  case leaveGroup6 group =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .leaveGroup6 group answer next ran, rfl⟩
  case setReceiveLimit limit =>
    obtain ⟨next, ran⟩ := returns
    exact ⟨_, .setReceiveLimit limit next ran, rfl⟩
  case setReassemblyTimeout timeout =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .setReassemblyTimeout timeout answer next ran, rfl⟩
  case setHardwareAddr address =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .setHardwareAddr address answer next ran, rfl⟩
  case learnNeighbour4 address link =>
    obtain ⟨next, told, ran⟩ := returns
    exact ⟨_, .learnNeighbour4 address link next told ran, rfl⟩
  case drawPort =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .drawPort answer next ran, rfl⟩
  case sourceFor remote =>
    obtain ⟨answer, ran⟩ := returns
    exact ⟨_, .sourceFor remote answer ran, rfl⟩
  case directedBroadcast remote =>
    obtain ⟨answer, ran⟩ := returns
    exact ⟨_, .directedBroadcast remote answer ran, rfl⟩
  case deviceIpMtu =>
    obtain ⟨answer, ran⟩ := returns
    exact ⟨_, .deviceIpMtu answer ran, rfl⟩
  case readNow =>
    obtain ⟨answer, ran⟩ := returns
    exact ⟨_, .readNow answer ran, rfl⟩
  case readAddressing =>
    obtain ⟨answer, ran⟩ := returns
    exact ⟨_, .readAddressing answer ran, rfl⟩
  case readIpAddrs =>
    obtain ⟨answer, ran⟩ := returns
    exact ⟨_, .readIpAddrs answer ran, rfl⟩
  case readRoutes =>
    obtain ⟨answer, ran⟩ := returns
    exact ⟨_, .readRoutes answer ran, rfl⟩
  case readHardwareAddr =>
    obtain ⟨answer, ran⟩ := returns
    exact ⟨_, .readHardwareAddr answer ran, rfl⟩
  case readMedium =>
    obtain ⟨answer, ran⟩ := returns
    exact ⟨_, .readMedium answer ran, rfl⟩
  case readReceiveLimit =>
    obtain ⟨answer, ran⟩ := returns
    exact ⟨_, .readReceiveLimit answer ran, rfl⟩
  case readReassemblyTimeout =>
    obtain ⟨answer, ran⟩ := returns
    exact ⟨_, .readReassemblyTimeout answer ran, rfl⟩
  case readAnyIp =>
    obtain ⟨answer, ran⟩ := returns
    exact ⟨_, .readAnyIp answer ran, rfl⟩
  case hasGroup4 group =>
    obtain ⟨answer, ran⟩ := returns
    exact ⟨_, .hasGroup4 group answer ran, rfl⟩
  case hasGroup6 group =>
    obtain ⟨answer, ran⟩ := returns
    exact ⟨_, .hasGroup6 group answer ran, rfl⟩
  case udpMaxSizes source remote tos =>
    obtain ⟨answer, ran⟩ := returns
    exact ⟨_, .udpMaxSizes source remote tos answer ran, rfl⟩
  case addTcp =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .addTcp answer next ran, rfl⟩
  case removeTcp handle minted =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .removeTcp handle minted answer next ran, rfl⟩
  case releaseTcp handle minted =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .releaseTcp handle minted answer next ran, rfl⟩
  case accept listener minted =>
    obtain ⟨answer, next, kept, ran⟩ := returns
    exact ⟨_, .accept listener minted answer next kept ran, rfl⟩
  case listen handle minted endpoint =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .listen handle minted endpoint answer next ran, rfl⟩
  case connect handle minted remote endpoint =>
    obtain ⟨answer, next, context, ran⟩ := returns
    exact ⟨_, .connect handle minted remote endpoint answer next context ran, rfl⟩
  case setTcpOptions handle minted options =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .setTcpOptions handle minted options answer next ran, rfl⟩
  case closeTcp handle minted =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .closeTcp handle minted answer next ran, rfl⟩
  case abortTcp handle minted =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .abortTcp handle minted answer next ran, rfl⟩
  case takeTcpIcmpError handle minted =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .takeTcpIcmpError handle minted answer next ran, rfl⟩
  case takeAbandoned handle minted =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .takeAbandoned handle minted answer next ran, rfl⟩
  case tcpSendSlice handle minted data =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .tcpSendSlice handle minted data answer next ran, rfl⟩
  case tcpSendRoom handle minted =>
    obtain ⟨answer, back, ran⟩ := returns
    cases answer with
    | Ok lent => exact ⟨_, .tcpSendRoom handle minted (.Ok lent) back lent ran
        (fun _ same => by cases same; rfl), rfl⟩
    | Err e => exact ⟨_, .tcpSendRoom handle minted (.Err e) back (Slice.new U8) ran
        (fun _ same => by cases same), rfl⟩
  case tcpSendWritten handle minted count =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .tcpSendWritten handle minted count answer next ran, rfl⟩
  case tcpRecvSlice handle minted out =>
    obtain ⟨answer, next, filled, ran⟩ := returns
    exact ⟨_, .tcpRecvSlice handle minted out answer next filled ran, rfl⟩
  case tcpConsume handle minted count =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .tcpConsume handle minted count answer next ran, rfl⟩
  case tcpStatus handle minted =>
    obtain ⟨answer, ran⟩ := returns
    exact ⟨_, .tcpStatus handle minted answer ran, rfl⟩
  case tcpOptions handle minted =>
    obtain ⟨answer, ran⟩ := returns
    exact ⟨_, .tcpOptions handle minted answer ran, rfl⟩
  case tcpReadable handle minted =>
    obtain ⟨answer, ran⟩ := returns
    exact ⟨_, .tcpReadable handle minted answer ran, rfl⟩
  case tcpPeek handle minted max =>
    obtain ⟨answer, ran⟩ := returns
    exact ⟨_, .tcpPeek handle minted max answer ran, rfl⟩
  case tcpPeekSlice handle minted out =>
    obtain ⟨answer, next, filled, ran⟩ := returns
    exact ⟨_, .tcpPeekSlice handle minted out answer next filled ran, rfl⟩
  case addUdp =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .addUdp answer next ran, rfl⟩
  case removeUdp handle minted =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .removeUdp handle minted answer next ran, rfl⟩
  case closeUdp handle minted =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .closeUdp handle minted answer next ran, rfl⟩
  case bindUdp handle minted endpoint =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .bindUdp handle minted endpoint answer next ran, rfl⟩
  case setUdpOptions handle minted options =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .setUdpOptions handle minted options answer next ran, rfl⟩
  case takeUdpError handle minted =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .takeUdpError handle minted answer next ran, rfl⟩
  case permitBootstrap handle minted =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .permitBootstrap handle minted answer next ran, rfl⟩
  case endBootstrap handle minted =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .endBootstrap handle minted answer next ran, rfl⟩
  case udpSendSlice handle minted data to_ =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .udpSendSlice handle minted data to_ answer next ran, rfl⟩
  case udpSendRoom handle minted len to_ =>
    obtain ⟨answer, back, ran⟩ := returns
    cases answer with
    | Ok lent => exact ⟨_, .udpSendRoom handle minted len to_ (.Ok lent) back lent ran
        (fun _ same => by cases same; rfl), rfl⟩
    | Err e => exact ⟨_, .udpSendRoom handle minted len to_ (.Err e) back (Slice.new U8) ran
        (fun _ same => by cases same), rfl⟩
  case udpSendWritten handle minted =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .udpSendWritten handle minted answer next ran, rfl⟩
  case giveUpUdpRoom handle minted =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .giveUpUdpRoom handle minted answer next ran, rfl⟩
  case udpRecv handle minted =>
    obtain ⟨answer, next, ran⟩ := returns
    exact ⟨_, .udpRecv handle minted answer next ran, rfl⟩
  case udpRecvSlice handle minted out =>
    obtain ⟨answer, next, filled, ran⟩ := returns
    exact ⟨_, .udpRecvSlice handle minted out answer next filled ran, rfl⟩
  case udpStatus handle minted =>
    obtain ⟨answer, ran⟩ := returns
    exact ⟨_, .udpStatus handle minted answer ran, rfl⟩
  case udpOptions handle minted =>
    obtain ⟨answer, ran⟩ := returns
    exact ⟨_, .udpOptions handle minted answer ran, rfl⟩
  case udpPeek handle minted =>
    obtain ⟨answer, ran⟩ := returns
    exact ⟨_, .udpPeek handle minted answer ran, rfl⟩
  case udpPeekOptions handle minted =>
    obtain ⟨answer, ran⟩ := returns
    exact ⟨_, .udpPeekOptions handle minted answer ran, rfl⟩
  case udpPeekSlice handle minted out =>
    obtain ⟨answer, filled, ran⟩ := returns
    exact ⟨_, .udpPeekSlice handle minted out answer filled ran, rfl⟩

#print axioms PublicAsk.Returns.call

end StackGlue.Poll
