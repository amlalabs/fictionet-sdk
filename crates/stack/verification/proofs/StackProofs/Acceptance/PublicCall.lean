import StackProofs.Acceptance.TcpMisfit

/-! # The public calls of a network

`PublicCall p before after` is one native call `net` can make, with what it was
given, what it answered and the native run that gave the answer. `after` is the
state before with the part the call returned in its place. Errors, stale handles,
empty reads and polls with no frame are answers like any other.

A call that lends octets (`send_room`) ends when the loan does: `written` is what
the caller left there.

`tcp_mut`, `udp_mut` and `by_ref` only lend a table, and change nothing. They have no row:
the row is the call made on the view.

A caller gets a handle only from the sockets, or as a clone of one it has: its fields
are private, and the sockets give out none with tag zero. `minted` says so. The handle may be stale, or of another set.
So may the handles in a listener (`ListenerMinted`): it can be a copy from before the last `accept`.

Addresses, routes and the hardware address are kept below `net`: `setIpAddrs` and
`setRoutes` are the interface's calls (IP keeps the lists and chooses the routing), and
`setHardwareAddr` the stack's, which is the link's. `setIpAddrs`, `setAnyIp` and `applyRoutes` tell
the sockets: what waited may go now. `setIpAddrs` also gives them the interface's clock, and IP
what the link has for it. `learnNeighbour4` is the stack's too: the link learns the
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

/-- `minted` for a listener: the handles it has. And it has a port, no hop limit of zero, and buffers that a socket can have,
for its fields are private too, and `listen` and `set_listener_options` make no other. Every listener that a program gets is so
(`listener_minted`). -/
structure ListenerMinted (listener : sockets.listener.Listening) : Prop where
  first : ∀ h, listener.first = some h → h.tag ≠ 0#u64
  last : ∀ h, listener.last = some h → h.tag ≠ 0#u64
  port : listener.«local».port ≠ 0#u16
  hop : listener.options.hop_limit ≠ some 0#u8
  buffers : ¬ StackAccept.TcpMisfit listener.buffers

/-- `Ipv4Options::new` made these options, or they are the `NONE` that new settings have. The fields of the type are
private, so a program has no others. -/
def MadeByNew (options : fictionet_layer_ip.options4.SendOptions) : Prop :=
  options = fictionet_layer_ip.options4.SendOptions.NONE ∨
    ∃ octets, fictionet_layer_ip.options4.SendOptions.new octets = ok (.Ok options)

inductive PublicCall (p : PublicProfile) (before : p.State) : p.State → Type where
  -- Polls and the wake reads.
  | poll (timestamp : fictionet_core.Time) (answer : iface.PollResult) (next : p.State)
      (ran : iface.InterfaceOf.poll p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
        ok (answer, next.toTuple)) :
      PublicCall p before next
  | pollIngressSingle (timestamp : fictionet_core.Time) (answer : iface.PollIngressSingleResult) (next : p.State)
      (ran : iface.ingress.InterfaceOf.poll_ingress_single p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp
        before.dev before.sockets = ok (answer, next.toTuple)) :
      PublicCall p before next
  | pollEgress (timestamp : fictionet_core.Time) (answer : iface.PollResult) (next : p.State)
      (ran : iface.egress.InterfaceOf.poll_egress p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev
        before.sockets = ok (answer, next.toTuple)) :
      PublicCall p before next
  | pollAt (timestamp : fictionet_core.Time) (answer : Option fictionet_core.Time)
      (ran : iface.InterfaceOf.poll_at p.link.mem p.ip.mem p.tcp p.udp before.ifaceState timestamp before.sockets = ok answer) :
      PublicCall p before before
  | pollDelay (timestamp : fictionet_core.Time) (answer : Option core.time.Duration)
      (ran : iface.InterfaceOf.poll_delay p.link.mem p.ip.mem p.tcp p.udp before.ifaceState timestamp before.sockets = ok answer) :
      PublicCall p before before
  -- What sets the interface.
  | setIpAddrs (cidrs : Slice fictionet_core.addresses.Cidr) (answer : Bool) (next : p.Iface) (told : p.Sockets)
      (ran : iface.InterfaceOf.set_ip_addrs p.link.mem p.ip.mem p.tcp p.udp before.ifaceState cidrs before.sockets = ok (answer, next, told)) :
      PublicCall p before ((before.withIface next).withSockets told)
  | setRoutes (routes : Slice fictionet_layer_ip.given.GivenRoute) (answer : Bool) (next : p.Iface)
      (ran : iface.InterfaceOf.set_routes p.link.mem p.ip.mem before.ifaceState routes = ok (answer, next)) :
      PublicCall p before (before.withIface next)
  /-- The routes set since the last poll, put in force before the next one. No program makes this call alone: `set_routes` of
  `net` makes it last. A trace may have it anywhere, so what holds of every trace holds wherever it stands. -/
  | applyRoutes (next : p.Iface) (told : p.Sockets) (waits : before.ifaceState.changed = true)
      (ran : iface.InterfaceOf.apply_routes p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets = ok (next, told)) :
      PublicCall p before ((before.withIface next).withSockets told)
  | setAnyIp (on : Bool) (next : p.Iface) (told : p.Sockets)
      (ran : iface.InterfaceOf.set_any_ip p.link.mem p.ip.mem p.tcp p.udp before.ifaceState on before.sockets = ok (next, told)) :
      PublicCall p before ((before.withIface next).withSockets told)
  | joinGroup4 (group : U32) (answer : Bool) (next : p.Iface)
      (ran : iface.settings.InterfaceOf.join_group4 p.link.mem p.ip.mem before.ifaceState group = ok (answer, next)) :
      PublicCall p before (before.withIface next)
  | joinGroup6 (group : U128) (answer : Bool) (next : p.Iface)
      (ran : iface.settings.InterfaceOf.join_group6 p.link.mem p.ip.mem before.ifaceState group = ok (answer, next)) :
      PublicCall p before (before.withIface next)
  | leaveGroup4 (group : U32) (answer : Bool) (next : p.Iface)
      (ran : iface.settings.InterfaceOf.leave_group4 p.link.mem p.ip.mem before.ifaceState group = ok (answer, next)) :
      PublicCall p before (before.withIface next)
  | leaveGroup6 (group : U128) (answer : Bool) (next : p.Iface)
      (ran : iface.settings.InterfaceOf.leave_group6 p.link.mem p.ip.mem before.ifaceState group = ok (answer, next)) :
      PublicCall p before (before.withIface next)
  | setReceiveLimit (limit : Usize) (next : p.Iface)
      (ran : iface.settings.InterfaceOf.set_receive_limit p.link.mem p.ip.mem before.ifaceState limit = ok next) :
      PublicCall p before (before.withIface next)
  | setReassemblyTimeout (timeout : core.time.Duration) (answer : Bool) (next : p.Iface)
      (ran : iface.settings.InterfaceOf.set_reassembly_timeout p.link.mem p.ip.mem before.ifaceState timeout = ok (answer, next)) :
      PublicCall p before (before.withIface next)
  | setHardwareAddr (address : Option (Std.Array U8 6#usize)) (answer : Bool) (next : p.Iface)
      (ran : iface.settings.InterfaceOf.set_hardware_addr p.link.mem p.ip.mem before.ifaceState address = ok (answer, next)) :
      PublicCall p before (before.withIface next)
  | learnNeighbour4 (address : U32) (link : Std.Array U8 6#usize) (next : p.Iface) (told : p.Sockets)
      (ran : iface.settings.InterfaceOf.learn_neighbour4 p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets address link =
        ok (next, told)) :
      PublicCall p before ((before.withIface next).withSockets told)
  -- What reads the interface.
  | sourceFor (remote : fictionet_core.addresses.Address) (answer : Option fictionet_core.addresses.Address)
      (ran : iface.settings.InterfaceOf.source_for p.link.mem p.ip.mem before.ifaceState remote = ok answer) :
      PublicCall p before before
  | readNow (answer : fictionet_core.Time)
      (ran : iface.InterfaceOf.impl.now p.link.mem p.ip.mem before.ifaceState = ok answer) :
      PublicCall p before before
  | readAddressing (answer : iface.Addressing)
      (ran : iface.InterfaceOf.addressing p.link.mem p.ip.mem before.ifaceState = ok answer) :
      PublicCall p before before
  | readIpAddrs (answer : Slice fictionet_core.addresses.Cidr)
      (ran : iface.InterfaceOf.ip_addrs p.link.mem p.ip.mem before.ifaceState = ok answer) :
      PublicCall p before before
  | readRoutes (answer : Slice fictionet_layer_ip.given.GivenRoute)
      (ran : iface.InterfaceOf.routes p.link.mem p.ip.mem before.ifaceState = ok answer) :
      PublicCall p before before
  | readHardwareAddr (answer : Option (Std.Array U8 6#usize))
      (ran : iface.settings.InterfaceOf.hardware_addr p.link.mem p.ip.mem before.ifaceState = ok answer) :
      PublicCall p before before
  | readMedium (answer : fictionet_layer_link.Medium)
      (ran : iface.settings.InterfaceOf.medium p.link.mem p.ip.mem before.ifaceState = ok answer) :
      PublicCall p before before
  | readReceiveLimit (answer : Usize)
      (ran : iface.settings.InterfaceOf.receive_limit p.link.mem p.ip.mem before.ifaceState = ok answer) :
      PublicCall p before before
  | readReassemblyTimeout (answer : core.time.Duration)
      (ran : iface.settings.InterfaceOf.reassembly_timeout p.link.mem p.ip.mem before.ifaceState = ok answer) :
      PublicCall p before before
  | readAnyIp (answer : Bool)
      (ran : iface.settings.InterfaceOf.any_ip p.link.mem p.ip.mem before.ifaceState = ok answer) :
      PublicCall p before before
  | hasGroup4 (group : U32) (answer : Bool)
      (ran : iface.settings.InterfaceOf.has_group4 p.link.mem p.ip.mem before.ifaceState group = ok answer) :
      PublicCall p before before
  | hasGroup6 (group : U128) (answer : Bool)
      (ran : iface.settings.InterfaceOf.has_group6 p.link.mem p.ip.mem before.ifaceState group = ok answer) :
      PublicCall p before before
  | udpMaxSizes (source : fictionet_core.addresses.Address) (remote : fictionet_core.addresses.Address)
    (tos : U8) (answer : Usize × Usize)
      (ran : iface.settings.InterfaceOf.udp_max_sizes p.link.mem p.ip.mem before.ifaceState source remote tos = ok answer) :
      PublicCall p before before
  -- TCP sockets: their life, options and reports.
  | addTcp (buffers : sockets.layout.TcpBuffers) (answer : core.result.Result sockets.TcpHandle sockets.Full)
    (next : p.Sockets)
      (ran : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets buffers = ok (answer, next)) :
      PublicCall p before (before.withSockets next)
  | removeTcp (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.Sockets)
      (ran : sockets.SocketSet.remove_tcp p.tcp p.udp before.sockets handle = ok (answer, next)) :
      PublicCall p before (before.withSockets next)
  | releaseTcp (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.Sockets)
      (ran : sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok (answer, next)) :
      PublicCall p before (before.withSockets next)
  /-- A listener: as many sockets as `backlog` says, each in LISTEN on `local`. -/
  | openListener («local» : sockets.ListenEndpoint) (backlog : Usize) (buffers : sockets.layout.TcpBuffers)
    (options : sockets.tcp.TcpOptions)
    (answer : core.result.Result sockets.listener.Listening sockets.listener.OpenError) (next : p.Sockets)
      (ran : sockets.listener.SocketSet.listen p.tcp p.udp before.sockets «local» backlog buffers options = ok (answer, next)) :
      PublicCall p before (before.withSockets next)
  | accept (listener : sockets.listener.Listening) (minted : ListenerMinted listener)
    (answer : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError)
    (next : p.Sockets) (kept : sockets.listener.Listening)
      (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener = ok (answer, next, kept)) :
      PublicCall p before (before.withSockets next)
  | closeListener (listener : sockets.listener.Listening) (minted : ListenerMinted listener)
    (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.Sockets)
      (ran : sockets.listener.SocketSet.close_listener p.tcp p.udp before.sockets listener = ok (answer, next)) :
      PublicCall p before (before.withSockets next)
  | abortListener (listener : sockets.listener.Listening) (minted : ListenerMinted listener)
    (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.Sockets)
      (ran : sockets.listener.SocketSet.abort_listener p.tcp p.udp before.sockets listener = ok (answer, next)) :
      PublicCall p before (before.withSockets next)
  | setListenerOptions (listener : sockets.listener.Listening) (minted : ListenerMinted listener)
    (options : sockets.tcp.TcpOptions) (answer : core.result.Result Unit sockets.tcp.OptionsError) (next : p.TcpTable)
    (kept : sockets.listener.Listening)
      (ran : sockets.calls.TcpCallsMutATcpSockets.set_listener_options p.tcp before.sockets.tcp listener options =
        ok (answer, next, kept)) :
      PublicCall p before (before.withTcp next)
  | listen (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (endpoint : sockets.ListenEndpoint)
    (answer : core.result.Result Unit sockets.tcp.ListenError) (next : p.TcpTable)
      (ran : sockets.calls.TcpCallsMutATcpSockets.listen p.tcp before.sockets.tcp handle endpoint = ok (answer, next)) :
      PublicCall p before (before.withTcp next)
  | connect (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (remote : addresses.Endpoint)
    (endpoint : sockets.ListenEndpoint) (answer : core.result.Result Unit sockets.tcp.ConnectError)
    (next : p.TcpTable) (nextIface : p.Iface)
      (ran : sockets.calls.TcpCallsMutATcpSockets.connect p.tcp p.link.mem p.ip.mem before.sockets.tcp handle before.ifaceState
        remote endpoint = ok (answer, next, nextIface)) :
      PublicCall p before { before with ifaceState := nextIface, sockets := { before.sockets with tcp := next } }
  | setTcpOptions (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (options : sockets.tcp.TcpOptions)
    (answer : core.result.Result Unit sockets.tcp.OptionsError) (next : p.TcpTable)
      (ran : sockets.calls.TcpCallsMutATcpSockets.set_options p.tcp before.sockets.tcp handle options = ok (answer, next)) :
      PublicCall p before (before.withTcp next)
  | closeTcp (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.tcp.CloseError) (next : p.TcpTable)
      (ran : sockets.calls.TcpCallsMutATcpSockets.close p.tcp before.sockets.tcp handle = ok (answer, next)) :
      PublicCall p before (before.withTcp next)
  | abortTcp (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.TcpTable)
      (ran : sockets.calls.TcpCallsMutATcpSockets.abort p.tcp before.sockets.tcp handle = ok (answer, next)) :
      PublicCall p before (before.withTcp next)
  | takeTcpIcmpError (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (answer : core.result.Result
    (Option fictionet_interface_datagrams.IcmpMessage) sockets.InvalidHandle) (next : p.TcpTable)
      (ran : sockets.calls.TcpCallsMutATcpSockets.take_icmp_error p.tcp before.sockets.tcp handle = ok (answer, next)) :
      PublicCall p before (before.withTcp next)
  | takeAbandoned (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result U64 sockets.InvalidHandle) (next : p.TcpTable)
      (ran : sockets.calls.TcpCallsMutATcpSockets.take_abandoned p.tcp before.sockets.tcp handle = ok (answer, next)) :
      PublicCall p before (before.withTcp next)
  -- TCP data.
  | tcpSendSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (data : Slice U8)
    (answer : core.result.Result Usize sockets.tcp.SendError) (next : p.TcpTable)
      (ran : sockets.calls.TcpCallsMutATcpSockets.send_slice p.tcp before.sockets.tcp handle data = ok (answer, next)) :
      PublicCall p before (before.withTcp next)
  | tcpSendRoom (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (answer : core.result.Result
    (Slice U8) sockets.tcp.SendError) (back : core.result.Result (Slice U8) sockets.tcp.SendError → p.TcpTable)
    (written : Slice U8)
      (ran : sockets.calls.TcpCallsMutATcpSockets.send_room p.tcp before.sockets.tcp handle = ok (answer, back))
      (length : ∀ lent, answer = .Ok lent → written.length = lent.length) :
      PublicCall p before (before.withTcp (back (loanReturned answer written)))
  | tcpSendWritten (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (count : Usize)
    (answer : core.result.Result Unit sockets.tcp.SendError) (next : p.TcpTable)
      (ran : sockets.calls.TcpCallsMutATcpSockets.send_written p.tcp before.sockets.tcp handle count = ok (answer, next)) :
      PublicCall p before (before.withTcp next)
  | tcpRecvSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (out : Slice U8)
    (answer : core.result.Result Usize sockets.tcp.RecvError) (next : p.TcpTable) (filled : Slice U8)
      (ran : sockets.calls.TcpCallsMutATcpSockets.recv_slice p.tcp before.sockets.tcp handle out = ok
      (answer, next, filled)) :
      PublicCall p before (before.withTcp next)
  | tcpConsume (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (count : Usize)
    (answer : core.result.Result Unit sockets.tcp.RecvError) (next : p.TcpTable)
      (ran : sockets.calls.TcpCallsMutATcpSockets.consume p.tcp before.sockets.tcp handle count = ok (answer, next)) :
      PublicCall p before (before.withTcp next)
  | tcpPeekSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (out : Slice U8)
    (answer : core.result.Result Usize sockets.tcp.RecvError) (next : p.TcpTable) (filled : Slice U8)
      (ran : sockets.calls.TcpCallsMutATcpSockets.peek_slice p.tcp before.sockets.tcp handle out = ok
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
  | listenerStatus (listener : sockets.listener.Listening) (minted : ListenerMinted listener)
    (answer : core.result.Result (Option sockets.tcp.TcpStatus) sockets.InvalidHandle)
      (ran : sockets.listener.TcpSockets.listener_status p.tcp before.sockets.tcp listener = ok answer) :
      PublicCall p before before
  | listenerOptions (listener : sockets.listener.Listening) (minted : ListenerMinted listener)
    (answer : core.result.Result sockets.tcp.TcpOptions sockets.InvalidHandle)
      (ran : sockets.listener.TcpSockets.listener_options p.tcp before.sockets.tcp listener = ok answer) :
      PublicCall p before before
  | tcpPeek (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (max : Usize) (answer : core.result.Result
    (Slice U8) sockets.tcp.RecvError)
      (ran : sockets.tcp_data.TcpSockets.peek p.tcp before.sockets.tcp handle max = ok answer) :
      PublicCall p before before
  -- UDP sockets: their life, options and reports.
  | addUdp (buffers : sockets.layout.UdpBuffers) (answer : core.result.Result sockets.UdpHandle sockets.Full)
    (next : p.Sockets)
      (ran : sockets.SocketSet.add_udp p.tcp p.udp before.sockets buffers = ok (answer, next)) :
      PublicCall p before (before.withSockets next)
  | removeUdp (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.Sockets)
      (ran : sockets.SocketSet.remove_udp p.tcp p.udp before.sockets handle = ok (answer, next)) :
      PublicCall p before (before.withSockets next)
  | closeUdp (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.UdpTable)
      (ran : sockets.calls.UdpCallsMutAUdpSockets.close p.udp before.sockets.udp handle = ok (answer, next)) :
      PublicCall p before (before.withUdp next)
  | bindUdp (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (endpoint : sockets.ListenEndpoint)
    (answer : core.result.Result Unit sockets.udp.BindError) (next : p.Sockets)
      (ran : iface.InterfaceOf.bind_udp p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets handle endpoint = ok (answer, next)) :
      PublicCall p before (before.withSockets next)
  | setUdpOptions (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (options : sockets.udp.UdpOptions)
    (made : MadeByNew options.ip_options) (answer : core.result.Result Unit sockets.udp.UdpOptionsError) (next : p.UdpTable)
      (ran : sockets.calls.UdpCallsMutAUdpSockets.set_options p.udp before.sockets.udp handle options = ok
      (answer, next)) :
      PublicCall p before (before.withUdp next)
  | takeUdpError (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (answer : core.result.Result
    (Option sockets.udp.UdpError) sockets.InvalidHandle) (next : p.UdpTable)
      (ran : sockets.calls.UdpCallsMutAUdpSockets.take_error p.udp before.sockets.udp handle = ok (answer, next)) :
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
      (ran : sockets.calls.UdpCallsMutAUdpSockets.send_slice p.udp p.link.mem p.ip.mem before.sockets.udp before.ifaceState handle data to_ = ok
      (answer, next)) :
      PublicCall p before (before.withUdp next)
  | udpSendRoom (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (len : Usize)
    (to_ : sockets.udp.UdpTo) (answer : core.result.Result (Slice U8) sockets.udp.UdpSendError)
    (back : core.result.Result (Slice U8) sockets.udp.UdpSendError → p.UdpTable) (written : Slice U8)
      (ran : sockets.calls.UdpCallsMutAUdpSockets.send_room p.udp p.link.mem p.ip.mem before.sockets.udp before.ifaceState handle len to_ = ok (answer, back))
      (length : ∀ lent, answer = .Ok lent → written.length = lent.length) :
      PublicCall p before (before.withUdp (back (loanReturned answer written)))
  | udpSendWritten (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.udp.UdpSendError) (next : p.UdpTable)
      (ran : sockets.calls.UdpCallsMutAUdpSockets.send_written p.udp p.link.mem p.ip.mem before.sockets.udp before.ifaceState handle = ok (answer, next)) :
      PublicCall p before (before.withUdp next)
  | giveUpUdpRoom (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (next : p.UdpTable)
      (ran : sockets.calls.UdpCallsMutAUdpSockets.give_up_room p.udp before.sockets.udp handle = ok (answer, next)) :
      PublicCall p before (before.withUdp next)
  | udpRecv (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (answer : core.result.Result
    (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError) (next : p.UdpTable)
      (ran : sockets.calls.UdpCallsMutAUdpSockets.recv p.udp before.sockets.udp handle = ok (answer, next)) :
      PublicCall p before (before.withUdp next)
  | udpRecvSlice (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (out : Slice U8)
    (answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError) (next : p.UdpTable)
    (filled : Slice U8)
      (ran : sockets.calls.UdpCallsMutAUdpSockets.recv_slice p.udp before.sockets.udp handle out = ok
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
