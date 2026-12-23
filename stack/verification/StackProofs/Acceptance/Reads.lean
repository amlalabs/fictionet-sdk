import StackProofs.Acceptance.Sent

/-! # What the calls that only read tell the program

A program asks which groups, addresses, routes and settings the interface has, and for the options
and the status of a socket. `ReadsTrue` says that each answer is what the program itself set, or, for
the status of a connection, what TCP's and UDP's records say of it.

The state of a connection is the one of RFC 9293 3.3.2, read from the record by the functions `rfc/tcp`
has for each state (`stateOf`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)
open IpLayerHost IpLayerTop
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

noncomputable section

open Classical

variable (o : Offsets) (s : Settings) (r : Records) (g : Program) (addressing : iface.Addressing)

/-! ## Options -/

/-- The options read are the ones set. Times are kept in whole milliseconds, and an ACK waits 200 ms at
most. -/
structure SameOptions (asked read : sockets.tcp.TcpOptions) : Prop where
  timeout : millisOf read.timeout = millisOf asked.timeout
  keepAlive : millisOf read.keep_alive = millisOf asked.keep_alive
  ackDelay : (read.ack_delay.elim 0 (·.micros.val / 1000)) = min 200 (asked.ack_delay.elim 0 (·.micros.val / 1000))
  nagle : read.nagle_enabled = asked.nagle_enabled
  hopLimit : read.hop_limit = asked.hop_limit
  tos : read.tos = asked.tos
  congestion : read.congestion_control = asked.congestion_control
  timestamps : read.timestamps = asked.timestamps

/-! ## The status of a TCP socket -/

/-- The state of a connection with this log (RFC 9293 3.3.2). -/
def stateOf (a : Agreed) (log : List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage)) : sockets.tcp.State :=
  let trace := proj (entries log)
  if ended trace then .Closed
  else match phase a trace with
    | .start => if pastListen log then .SynSent else .Listen
    | .synSent => .SynSent
    | .synReceived => .SynReceived
    | .synchronized =>
      if timeWait a trace then .TimeWait
      else if TcpProtoSpec.closing a trace then .Closing
      else if finWait2 a trace then .FinWait2
      else if activeClose a trace then .FinWait1
      else if lastAck a trace then .LastAck
      else if (peerFinSeq a trace).isSome then .CloseWait
      else .Established

/-- `shown` is the end `socket` of a connection. -/
def IsEnd (socket : TcpProtoSpec.Lookup.Socket AddressesRoutes.Address) (shown : Option sockets.Endpoint) : Prop :=
  ∃ e, shown = some e ∧ e.port.val = socket.port.toNat ∧
    match socket.address, e.address with
    | .v4 a, .V4 octets => a.toNat = (core.num.U32.from_be_bytes octets).val
    | .v6 a, .V6 octets => a.toNat = (core.num.U128.from_be_bytes octets).val
    | _, _ => False

/-- The status of a TCP socket the program has. Quoted is what the documentation says of each field. -/
structure TcpStatusOf (h : sockets.TcpHandle) (status : sockets.tcp.TcpStatus) : Prop where
  /-- A socket that never opened a connection is CLOSED. One that owes the reset that ends it (RFC 1122
  4.2.2.13) is over already. -/
  state : match g.nm h with
    | none => status.state = .Closed
    | some nm => ConnectionNow o s r nm fun c log => status.state = stateOf c.agreed log ∨
        (awaitingRstClose (proj (entries log)) = true ∧ status.state = .Closed)
  /-- "Neither CLOSED nor TIME-WAIT." -/
  isOpen : status.is_open = true ↔ status.state ≠ .Closed ∧ status.state ≠ .TimeWait
  /-- "In LISTEN." -/
  isListening : status.is_listening = true ↔ status.state = .Listen
  /-- "Neither CLOSED, LISTEN nor TIME-WAIT." -/
  isActive : status.is_active = true ↔ status.state ≠ .Closed ∧ status.state ≠ .Listen ∧ status.state ≠ .TimeWait
  /-- "turns true when the handshake is done"; and not after CLOSE. -/
  maySend : status.may_send = true ↔ (status.state = .Established ∨ status.state = .CloseWait) ∧
    ∀ nm, g.nm h = some nm → ConnectionNow o s r nm fun _ log => userEnded log = false
  /-- "The connection may receive octets, or holds some unread, as it may once it is CLOSED." -/
  mayRecv : status.may_recv = true ↔ status.state = .Established ∨ status.state = .FinWait1 ∨
    status.state = .FinWait2 ∨ status.can_recv = true
  /-- "It may queue octets and the send buffer has room." -/
  canSend : status.can_send = true ↔ status.may_send = true ∧ ¬ BufferFull o s r g h
  /-- "Octets are ready to read." -/
  canRecv : status.can_recv = true ↔ ∃ nm, g.nm h = some nm ∧ ¬ NoneWaits o s r nm
  receives : status.recv_capacity = s.tcp.receive_bytes
  sends : status.send_capacity = s.tcp.send_bytes
  /-- "Octets ready to read": as many as a RECEIVE may give, and no more. -/
  ready : (status.recv_queue = 0#usize ↔ status.can_recv = false) ∧ ∀ nm, g.nm h = some nm →
    (∀ octets, Receivable o s r nm octets → octets.length ≤ status.recv_queue.val) ∧
    (status.recv_queue ≠ 0#usize → ∃ octets, octets.length = status.recv_queue.val ∧ Receivable o s r nm octets)
  /-- "Octets in the send buffer, sent and not acknowledged or not yet sent." -/
  queued : if status.state = .Closed then status.send_queue = 0#usize
    else ∀ nm, g.nm h = some nm → ConnectionNow o s r nm fun c log =>
      status.send_queue.val + ackedStreamOffset c.agreed (proj (entries log)) =
        written (entries log) + (if ourFinAcked c.agreed (proj (entries log)) then 1 else 0)
  /-- "The local end of the connection, once it has one", and the remote one. -/
  ends : if status.state = .Closed ∨ status.state = .Listen then status.«local» = none ∧ status.remote = none
    else ∀ nm, g.nm h = some nm → ConnectionNow o s r nm fun c _ =>
      IsEnd c.pair.localSocket status.«local» ∧ IsEnd c.pair.remoteSocket status.remote
  /-- "What the socket listens on, or listened on for its connection." -/
  listen : status.listen = if status.state = .Closed then ⟨none, 0#u16⟩ else (g.listens h).getD ⟨none, 0#u16⟩

/-! ## The status of a UDP socket -/

structure UdpStatusOf (h : sockets.UdpHandle) (status : sockets.udp.UdpStatus) : Prop where
  /-- "What it is bound to; port zero when unbound". -/
  endpoint : status.endpoint = { address := g.bound h, port := (g.port h).elim 0#u16 Prod.snd }
  isOpen : status.is_open = (g.port h).isSome
  /-- "A datagram waits to be read, possibly of no octets". -/
  ready : status.can_recv = true ↔ ∃ slot port octets from_, g.port h = some (slot, port) ∧
    ReceivableDatagram s r slot octets from_
  /-- The next datagram to read is among the "octets queued to read". -/
  readable : ∀ slot port octets from_, g.port h = some (slot, port) → ReceivableDatagram s r slot octets from_ →
    octets.length ≤ status.recv_queue.val
  /-- "The send queue has room for another datagram's entry", and the "octets queued to send". -/
  canSend : status.can_send = true ↔ ∀ slot port, g.port h = some (slot, port) → (waiting r slot).length < s.udp.entries.val
  queued : ∀ slot port, g.port h = some (slot, port) →
    status.send_queue.val = ((waiting r slot).map (·.2.data.length)).sum
  capacity : status.packet_recv_capacity = s.udp.entries ∧ status.packet_send_capacity = s.udp.entries ∧
    status.payload_recv_capacity = s.udp.payload_bytes ∧ status.payload_send_capacity = s.udp.payload_bytes

/-! ## All -/

/-- The source for a packet to `remote`: an address of the interface in the family of `remote`, for
IPv4 one on its network when there is one, and none only when the interface has none, or for
IPv6 when the host does not have those it was given: "A tentative address is not considered "assigned to an
interface"" (RFC 4862 5.4). -/
def SourceFor (remote : addresses.Address) : Option addresses.Address → Prop
  | none => ∀ c ∈ heldBy addressing (isV6 remote), isV6 remote = true ∧ NotHeld s r (FictionetSpec.Ip.natBytes 16 c.1)
  | some a => isV6 a = isV6 remote ∧ HoldsNow addressing a ∧
      (isV6 remote = false → OnNetwork addressing remote →
        ∃ c ∈ heldBy addressing false, c.1 = valueOf a ∧ Shares false c (valueOf remote))

/-- The answer of a call that only reads is true. -/
def ReadsTrue (step : Step) : Reading → Prop
  | .group v6 group joined => joined = true ↔ (v6, group) ∈ g.groups
  | .anyIp on => on = g.anyIp
  | .receiveLimit limit => limit = g.limit
  -- In whole milliseconds; the longest duration when they fit none.
  | .reassemblyTimeout wait => IpNow s r fun st => wait.micros.val = min (st.timeout4.val * 1000) U64.max
  | .hardware address => match s.medium with
    | .Ip => address = none
    | .Ethernet => ∃ a, address = some a ∧ LinkNow s r fun q => q.station.hw = a.val.map _root_.Link.ofWire
  | .medium medium => medium = s.medium
  | .mtu mtu => mtu = s.mtu
  | .addresses list => list = g.asked
  | .routes list => list = g.routes
  | .source remote answer => SourceFor s r step.addressing remote answer
  -- As the broadcast address of a network the interface is on (`DirectedBroadcast`).
  | .broadcast remote is => is = true ↔ ∃ c ∈ heldBy step.addressing false, c.2 < 31 ∧
      remote.val = c.1 / 2 ^ (32 - c.2) * 2 ^ (32 - c.2) + (2 ^ (32 - c.2) - 1)
  | .clock now => now.micros.val = step.now
  | .addressing addressing => addressing = step.addressing
  | .tcpOptions h (.Ok options) => h ∈ g.tcps ∧ SameOptions (g.options h) options
  | .tcpOptions h (.Err _) => h ∉ g.tcps
  | .tcpStatus h (.Ok status) => h ∈ g.tcps ∧ TcpStatusOf o s r g h status
  | .tcpStatus h (.Err _) => h ∉ g.tcps
  | .udpOptions h (.Ok options) => h ∈ g.udps ∧ options = g.udpOptions h
  | .udpOptions h (.Err _) => h ∉ g.udps
  | .udpStatus h (.Ok status) => h ∈ g.udps ∧ UdpStatusOf s r g h status
  | .udpStatus h (.Err _) => h ∉ g.udps

end

end StackAccept
