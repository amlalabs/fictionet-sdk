import StackProofs.Acceptance.PublicProfile

/-! # The public calls of a network

`PublicCall p before after` is one native call `net` can make, with what it was
given, what it answered and the native run that gave the answer. `after` is the
state before with the part the call returned in its place. Errors, stale handles,
empty reads and polls with no frame are answers like any other.

A call that lends octets (`send_room`) ends when the loan does: `written` is what
the caller left there.

A caller gets a handle only from the sockets, or as a clone of one it has: its fields
are private, and the sockets give out none with tag zero. `minted` says so. The handle may be stale, or of another set.

Addresses, routes and the hardware address are kept below `net`: `setIpAddrs` and
`setRoutes` are the interface's calls (IP keeps the lists and chooses the routing), and
`setHardwareAddr` the stack's, which is the link's. `setIpAddrs` and `setAnyIp` tell the
sockets: what waited may go now. `learnNeighbour4` is the stack's too: the link learns the
pair, and IP and the sockets are told that they may send. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- What goes back when a loan ends: the octets the caller left, or the refusal,
which lent nothing. -/
def loanReturned {E : Type} (answer : core.result.Result (Slice U8) E) (written : Slice U8) :
    core.result.Result (Slice U8) E :=
  match answer with
  | .Ok _ => .Ok written
  | .Err e => .Err e

inductive PublicCall (p : PublicProfile) (before : p.State) : p.State → Type where
  -- Polls, maintenance and the wake reads.
  | poll (timestamp : time.Instant) (answer : iface.PollResult) (next : p.State)
      (ran : iface.InterfaceOf.poll p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
        ok (answer, next.toTuple)) :
      PublicCall p before next
  | pollIngressSingle (timestamp : time.Instant) (answer : iface.PollIngressSingleResult) (next : p.State)
      (ran : iface.ingress.InterfaceOf.poll_ingress_single p.driver p.tcp p.udp before.ifaceState timestamp
        before.dev before.sockets = ok (answer, next.toTuple)) :
      PublicCall p before next
  | pollEgress (timestamp : time.Instant) (answer : iface.PollResult) (next : p.State)
      (ran : iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp before.ifaceState timestamp before.dev
        before.sockets = ok (answer, next.toTuple)) :
      PublicCall p before next
  | pollMaintenance (timestamp : time.Instant) (next : p.Iface) (nextSockets : p.Sockets)
      (ran : iface.InterfaceOf.poll_maintenance p.tcp p.udp before.ifaceState timestamp before.sockets =
        ok (next, nextSockets)) :
      PublicCall p before ((before.withIface next).withSockets nextSockets)
  | syncSockets (next : p.Sockets)
      (ran : iface.InterfaceOf.sync_sockets p.tcp p.udp before.ifaceState before.sockets = ok next) :
      PublicCall p before (before.withSockets next)
  | pollAt (timestamp : time.Instant) (answer : Option time.Instant) (next : p.Iface)
      (ran : iface.InterfaceOf.poll_at p.tcp p.udp before.ifaceState timestamp before.sockets = ok
      (answer, next)) :
      PublicCall p before (before.withIface next)
  | pollDelay (timestamp : time.Instant) (answer : Option time.Duration) (next : p.Iface)
      (ran : iface.InterfaceOf.poll_delay p.tcp p.udp before.ifaceState timestamp before.sockets = ok
      (answer, next)) :
      PublicCall p before (before.withIface next)
  -- What sets the interface.
  | setIpAddrs (cidrs : Slice fictionet_layer_ip.given.GivenCidr) (answer : Bool) (next : p.Iface) (told : p.Sockets)
      (ran : iface.InterfaceOf.set_ip_addrs p.tcp p.udp before.ifaceState cidrs before.sockets = ok (answer, next, told)) :
      PublicCall p before ((before.withIface next).withSockets told)
  | setRoutes (routes : Slice fictionet_layer_ip.given.GivenRoute) (answer : Bool) (next : p.Iface)
      (ran : iface.InterfaceOf.set_routes before.ifaceState routes = ok (answer, next)) :
      PublicCall p before (before.withIface next)
  | setAnyIp (on : Bool) (next : p.Iface) (told : p.Sockets)
      (ran : iface.InterfaceOf.set_any_ip p.tcp p.udp before.ifaceState on before.sockets = ok (next, told)) :
      PublicCall p before ((before.withIface next).withSockets told)
  | joinGroup4 (group : U32) (answer : Bool) (next : Stack p.R p.MB)
      (ran : Stack.join_group4 before.ifaceState.stack group = ok (answer, next)) :
      PublicCall p before (before.withStack next)
  | joinGroup6 (group : U128) (answer : Bool) (next : Stack p.R p.MB)
      (ran : Stack.join_group6 before.ifaceState.stack group = ok (answer, next)) :
      PublicCall p before (before.withStack next)
  | leaveGroup4 (group : U32) (answer : Bool) (next : Stack p.R p.MB)
      (ran : Stack.leave_group4 before.ifaceState.stack group = ok (answer, next)) :
      PublicCall p before (before.withStack next)
  | leaveGroup6 (group : U128) (answer : Bool) (next : Stack p.R p.MB)
      (ran : Stack.leave_group6 before.ifaceState.stack group = ok (answer, next)) :
      PublicCall p before (before.withStack next)
  | setReceiveLimit (limit : Usize) (next : Stack p.R p.MB)
      (ran : Stack.set_receive_limit before.ifaceState.stack limit = ok next) :
      PublicCall p before (before.withStack next)
  | setReassemblyTimeout (timeout : time.Duration) (answer : Bool) (next : Stack p.R p.MB)
      (ran : Stack.set_reassembly_timeout before.ifaceState.stack timeout = ok (answer, next)) :
      PublicCall p before (before.withStack next)
  | setHardwareAddr (address : Option (Std.Array U8 6#usize)) (answer : Bool) (next : Stack p.R p.MB)
      (ran : Stack.set_hardware_addr before.ifaceState.stack address = ok (answer, next)) :
      PublicCall p before (before.withStack next)
  | learnNeighbour4 (address : U32) (link : Std.Array U8 6#usize) (next : Stack p.R p.MB) (told : p.Sockets)
      (ran : Stack.learn_neighbour4 (sockets.SocketSet.Insts.Fictionet_stackUpper p.tcp p.udp)
        before.ifaceState.stack before.sockets address link = ok (next, told)) :
      PublicCall p before ((before.withStack next).withSockets told)
  | drawPort (answer : U16) (next : iface.context.Context)
      (ran : iface.context.Context.draw_port before.ifaceState.cx = ok (answer, next)) :
      PublicCall p before (before.withIface { before.ifaceState with cx := next })
  -- What reads the interface.
  | sourceFor (remote : fictionet_core.addresses.Address) (answer : Option fictionet_core.addresses.Address)
      (ran : Stack.source_for before.ifaceState.stack remote = ok answer) :
      PublicCall p before before
  | directedBroadcast (remote : U32) (answer : Bool)
      (ran : iface.context.Context.directed_broadcast before.ifaceState.cx remote = ok answer) :
      PublicCall p before before
  | deviceIpMtu (answer : U32)
      (ran : iface.context.Context.impl.device_ip_mtu before.ifaceState.cx = ok answer) :
      PublicCall p before before
  | readNow (answer : time.Instant)
      (ran : iface.InterfaceOf.impl.now before.ifaceState = ok answer) :
      PublicCall p before before
  | readAddressing (answer : iface.Addressing)
      (ran : iface.InterfaceOf.addressing before.ifaceState = ok answer) :
      PublicCall p before before
  | readIpAddrs (answer : Slice fictionet_layer_ip.given.GivenCidr)
      (ran : iface.InterfaceOf.ip_addrs before.ifaceState = ok answer) :
      PublicCall p before before
  | readRoutes (answer : Slice fictionet_layer_ip.given.GivenRoute)
      (ran : iface.InterfaceOf.routes before.ifaceState = ok answer) :
      PublicCall p before before
  | readHardwareAddr (answer : Option (Std.Array U8 6#usize))
      (ran : Stack.hardware_addr before.ifaceState.stack = ok answer) :
      PublicCall p before before
  | readMedium (answer : fictionet_layer_link.Medium)
      (ran : Stack.medium before.ifaceState.stack = ok answer) :
      PublicCall p before before
  | readReceiveLimit (answer : Usize)
      (ran : Stack.receive_limit before.ifaceState.stack = ok answer) :
      PublicCall p before before
  | readReassemblyTimeout (answer : time.Duration)
      (ran : Stack.reassembly_timeout before.ifaceState.stack = ok answer) :
      PublicCall p before before
  | readAnyIp (answer : Bool)
      (ran : Stack.any_ip before.ifaceState.stack = ok answer) :
      PublicCall p before before
  | hasGroup4 (group : U32) (answer : Bool)
      (ran : Stack.has_group4 before.ifaceState.stack group = ok answer) :
      PublicCall p before before
  | hasGroup6 (group : U128) (answer : Bool)
      (ran : Stack.has_group6 before.ifaceState.stack group = ok answer) :
      PublicCall p before before
  | udpMaxSizes (source : fictionet_core.addresses.Address) (remote : fictionet_core.addresses.Address)
    (tos : U8) (answer : Usize × Usize)
      (ran : Stack.udp_max_sizes before.ifaceState.stack source remote tos = ok answer) :
      PublicCall p before before
  -- TCP sockets: their life, options and reports.
  | addTcp (answer : core.result.Result sockets.TcpHandle sockets.Full) (next : p.Sockets)
      (ran : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (answer, next)) :
      PublicCall p before (before.withSockets next)
  | removeTcp (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.Sockets)
      (ran : sockets.SocketSet.remove_tcp p.tcp p.udp before.sockets handle = ok (answer, next)) :
      PublicCall p before (before.withSockets next)
  | releaseTcp (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.Sockets)
      (ran : sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok (answer, next)) :
      PublicCall p before (before.withSockets next)
  | accept (listener : sockets.listener.Listening)
    (minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64)
    (answer : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError)
    (next : p.Sockets) (kept : sockets.listener.Listening)
      (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener = ok (answer, next, kept)) :
      PublicCall p before (before.withSockets next)
  | listen (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (endpoint : sockets.ListenEndpoint)
    (answer : core.result.Result Unit sockets.tcp.ListenError) (next : p.TcpTable)
      (ran : sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp handle endpoint = ok (answer, next)) :
      PublicCall p before (before.withTcp next)
  | connect (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (remote : sockets.Endpoint)
    (endpoint : sockets.ListenEndpoint) (answer : core.result.Result Unit sockets.tcp.ConnectError)
    (next : p.TcpTable) (context : iface.context.Context)
      (ran : sockets.tcp_calls.TcpSockets.connect p.tcp before.sockets.tcp handle before.ifaceState.cx
        before.ifaceState.stack remote endpoint = ok (answer, next, context)) :
      PublicCall p before ({ before with ifaceState := { before.ifaceState with cx := context }, sockets :=
        { before.sockets with tcp := next } })
  | setTcpOptions (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (options : sockets.tcp.TcpOptions)
    (answer : core.result.Result Unit sockets.tcp.OptionsError) (next : p.TcpTable)
      (ran : sockets.tcp.TcpSockets.set_options p.tcp before.sockets.tcp handle options = ok (answer, next)) :
      PublicCall p before (before.withTcp next)
  | closeTcp (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.tcp.CloseError) (next : p.TcpTable)
      (ran : sockets.tcp_calls.TcpSockets.close p.tcp before.sockets.tcp handle = ok (answer, next)) :
      PublicCall p before (before.withTcp next)
  | abortTcp (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.TcpTable)
      (ran : sockets.tcp_calls.TcpSockets.abort p.tcp before.sockets.tcp handle = ok (answer, next)) :
      PublicCall p before (before.withTcp next)
  | takeTcpIcmpError (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (answer : core.result.Result
    (Option fictionet_interface_datagrams.IcmpMessage) sockets.InvalidHandle) (next : p.TcpTable)
      (ran : sockets.tcp_calls.TcpSockets.take_icmp_error p.tcp before.sockets.tcp handle = ok (answer, next)) :
      PublicCall p before (before.withTcp next)
  | takeAbandoned (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result U64 sockets.InvalidHandle) (next : p.TcpTable)
      (ran : sockets.tcp_calls.TcpSockets.take_abandoned p.tcp before.sockets.tcp handle = ok (answer, next)) :
      PublicCall p before (before.withTcp next)
  -- TCP data.
  | tcpSendSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (data : Slice U8)
    (answer : core.result.Result Usize sockets.tcp.SendError) (next : p.TcpTable)
      (ran : sockets.tcp_data.TcpSockets.send_slice p.tcp before.sockets.tcp handle data = ok (answer, next)) :
      PublicCall p before (before.withTcp next)
  | tcpSendRoom (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (answer : core.result.Result
    (Slice U8) sockets.tcp.SendError) (back : core.result.Result (Slice U8) sockets.tcp.SendError → p.TcpTable)
    (written : Slice U8)
      (ran : sockets.tcp_data.TcpSockets.send_room p.tcp before.sockets.tcp handle = ok (answer, back))
      (length : ∀ lent, answer = .Ok lent → written.length = lent.length) :
      PublicCall p before (before.withTcp (back (loanReturned answer written)))
  | tcpSendWritten (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (count : Usize)
    (answer : core.result.Result Unit sockets.tcp.SendError) (next : p.TcpTable)
      (ran : sockets.tcp_data.TcpSockets.send_written p.tcp before.sockets.tcp handle count = ok (answer, next)) :
      PublicCall p before (before.withTcp next)
  | tcpRecvSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (out : Slice U8)
    (answer : core.result.Result Usize sockets.tcp.RecvError) (next : p.TcpTable) (filled : Slice U8)
      (ran : sockets.tcp_data.TcpSockets.recv_slice p.tcp before.sockets.tcp handle out = ok
      (answer, next, filled)) :
      PublicCall p before (before.withTcp next)
  | tcpConsume (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (count : Usize)
    (answer : core.result.Result Unit sockets.tcp.RecvError) (next : p.TcpTable)
      (ran : sockets.tcp_data.TcpSockets.consume p.tcp before.sockets.tcp handle count = ok (answer, next)) :
      PublicCall p before (before.withTcp next)
  | tcpPeekSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (out : Slice U8)
    (answer : core.result.Result Usize sockets.tcp.RecvError) (next : p.TcpTable) (filled : Slice U8)
      (ran : sockets.tcp_data.TcpSockets.peek_slice p.tcp before.sockets.tcp handle out = ok
      (answer, next, filled)) :
      PublicCall p before (before.withTcp next)
  -- What reads a TCP socket.
  | tcpStatus (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result sockets.tcp.TcpStatus sockets.InvalidHandle)
      (ran : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok answer) :
      PublicCall p before before
  | tcpOptions (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result sockets.tcp.TcpOptions sockets.InvalidHandle)
      (ran : sockets.tcp.TcpSockets.options p.tcp before.sockets.tcp handle = ok answer) :
      PublicCall p before before
  | tcpReadable (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (answer : core.result.Result
    (Slice U8) sockets.tcp.RecvError)
      (ran : sockets.tcp_data.TcpSockets.readable p.tcp before.sockets.tcp handle = ok answer) :
      PublicCall p before before
  | tcpPeek (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (max : Usize) (answer : core.result.Result
    (Slice U8) sockets.tcp.RecvError)
      (ran : sockets.tcp_data.TcpSockets.peek p.tcp before.sockets.tcp handle max = ok answer) :
      PublicCall p before before
  -- UDP sockets: their life, options and reports.
  | addUdp (answer : core.result.Result sockets.UdpHandle sockets.Full) (next : p.Sockets)
      (ran : sockets.SocketSet.add_udp p.tcp p.udp before.sockets = ok (answer, next)) :
      PublicCall p before (before.withSockets next)
  | removeUdp (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.Sockets)
      (ran : sockets.SocketSet.remove_udp p.tcp p.udp before.sockets handle = ok (answer, next)) :
      PublicCall p before (before.withSockets next)
  | closeUdp (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.UdpTable)
      (ran : sockets.udp_calls.UdpSockets.close p.udp before.sockets.udp handle = ok (answer, next)) :
      PublicCall p before (before.withUdp next)
  | bindUdp (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (endpoint : sockets.ListenEndpoint)
    (answer : core.result.Result Unit sockets.udp.BindError) (next : p.Sockets)
      (ran : iface.InterfaceOf.bind_udp p.tcp p.udp before.ifaceState before.sockets handle endpoint = ok (answer, next)) :
      PublicCall p before (before.withSockets next)
  | setUdpOptions (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (options : sockets.udp.UdpOptions)
    (answer : core.result.Result Unit sockets.udp.UdpOptionsError) (next : p.UdpTable)
      (ran : sockets.udp_calls.UdpSockets.set_options p.udp before.sockets.udp handle options = ok
      (answer, next)) :
      PublicCall p before (before.withUdp next)
  | takeUdpError (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (answer : core.result.Result
    (Option sockets.udp.UdpError) sockets.InvalidHandle) (next : p.UdpTable)
      (ran : sockets.udp_calls.UdpSockets.take_error p.udp before.sockets.udp handle = ok (answer, next)) :
      PublicCall p before (before.withUdp next)
  | permitBootstrap (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.udp.BootstrapError) (next : p.Sockets)
      (ran : sockets.SocketSet.permit_ipv4_bootstrap p.tcp p.udp before.sockets handle = ok (answer, next)) :
      PublicCall p before (before.withSockets next)
  | endBootstrap (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.Sockets)
      (ran : sockets.SocketSet.end_ipv4_bootstrap p.tcp p.udp before.sockets handle = ok (answer, next)) :
      PublicCall p before (before.withSockets next)
  -- UDP data.
  | udpSendSlice (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (data : Slice U8)
    (to_ : sockets.udp.UdpTo) (answer : core.result.Result Unit sockets.udp.UdpSendError) (next : p.UdpTable)
      (ran : sockets.udp_calls.UdpSockets.send_slice p.udp before.sockets.udp before.ifaceState.stack handle data to_ = ok
      (answer, next)) :
      PublicCall p before (before.withUdp next)
  | udpSendRoom (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (len : Usize)
    (to_ : sockets.udp.UdpTo) (answer : core.result.Result (Slice U8) sockets.udp.UdpSendError)
    (back : core.result.Result (Slice U8) sockets.udp.UdpSendError → p.UdpTable) (written : Slice U8)
      (ran : sockets.udp_calls.UdpSockets.send_room p.udp before.sockets.udp before.ifaceState.stack handle len to_ = ok (answer, back))
      (length : ∀ lent, answer = .Ok lent → written.length = lent.length) :
      PublicCall p before (before.withUdp (back (loanReturned answer written)))
  | udpSendWritten (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.udp.UdpSendError) (next : p.UdpTable)
      (ran : sockets.udp_calls.UdpSockets.send_written p.udp before.sockets.udp before.ifaceState.stack handle = ok (answer, next)) :
      PublicCall p before (before.withUdp next)
  | giveUpUdpRoom (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.UdpTable)
      (ran : sockets.udp_calls.UdpSockets.give_up_room p.udp before.sockets.udp handle = ok (answer, next)) :
      PublicCall p before (before.withUdp next)
  | udpRecv (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (answer : core.result.Result
    (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError) (next : p.UdpTable)
      (ran : sockets.udp_calls.UdpSockets.recv p.udp before.sockets.udp handle = ok (answer, next)) :
      PublicCall p before (before.withUdp next)
  | udpRecvSlice (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (out : Slice U8)
    (answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError) (next : p.UdpTable)
    (filled : Slice U8)
      (ran : sockets.udp_calls.UdpSockets.recv_slice p.udp before.sockets.udp handle out = ok
      (answer, next, filled)) :
      PublicCall p before (before.withUdp next)
  -- What reads a UDP socket.
  | udpStatus (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result sockets.udp.UdpStatus sockets.InvalidHandle)
      (ran : sockets.udp_calls.UdpSockets.status p.udp before.sockets.udp handle = ok answer) :
      PublicCall p before before
  | udpOptions (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result sockets.udp.UdpOptions sockets.InvalidHandle)
      (ran : sockets.udp_calls.UdpSockets.options p.udp before.sockets.udp handle = ok answer) :
      PublicCall p before before
  | udpPeek (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (answer : core.result.Result
    (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError)
      (ran : sockets.udp_calls.UdpSockets.peek p.udp before.sockets.udp handle = ok answer) :
      PublicCall p before before
  | udpPeekOptions (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result (Slice U8) sockets.udp.UdpRecvError)
      (ran : sockets.udp_calls.UdpSockets.peek_options p.udp before.sockets.udp handle = ok answer) :
      PublicCall p before before
  | udpPeekSlice (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (out : Slice U8)
    (answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError) (filled : Slice U8)
      (ran : sockets.udp_calls.UdpSockets.peek_slice p.udp before.sockets.udp handle out = ok (answer, filled)) :
      PublicCall p before before

end StackGlue.Poll
