import StackProofs.Acceptance.ControlOwed
import StackProofs.Acceptance.IpOptions
import StackProofs.Acceptance.Program
import StackProofs.Acceptance.SocketState
import StackProofs.Acceptance.Takes
import StackProofs.Acceptance.TcpMisfit
import StackProofs.Acceptance.TcpTableMemory

/-! # When a call may be refused

A call is refused only for a reason named here. The reasons are those the public documentation of
the call gives and the RFC allows, said of what the program did, of the addresses the interface
shows, and of the records. A handle is unknown only when the program does not have the socket. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpError)
open IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll
open StackEffect.StorageSliceVec (memoryPlaces)

/-! ## Addresses, as the interface shows them -/

def Unspecified (a : addresses.Address) : Prop := valueOf a = 0

/-- No connection goes to it: unspecified, multicast, the limited broadcast address or that of the Link-Local prefix,
169.254.255.255 (RFC 9293 3.9.1.1: "A TCP implementation MUST reject as an error a local OPEN call for an invalid
remote IP address (e.g., a broadcast or multicast address)"; RFC 3927 2.6.2); nor to 127.0.0.0/8 ("Addresses of this form MUST NOT appear outside a host", RFC 1122
3.2.1.3 (g)) or 0.0.0.0/8 ("It MUST NOT be sent, except as a source address as part of an initialization
procedure by which the host learns its full IP address", (b)). -/
def NoRemote : addresses.Address → Prop
  | .V4 octets => let a := (core.num.U32.from_be_bytes octets).val
      a / 2 ^ 24 = 0 ∨ a / 2 ^ 24 = 127 ∨ a / 2 ^ 28 = 14 ∨ a = 2 ^ 32 - 1 ∨
        linkLocalBroadcast4 (natBytes 4 a) = true
  | .V6 octets => let a := (core.num.U128.from_be_bytes octets).val
      a = 0 ∨ a = 1 ∨ a / 2 ^ 120 = 255

/-- No datagram goes to it: 0.0.0.0/8, 127.0.0.0/8 (RFC 1122 3.2.1.3 (b) and (g), as for `NoRemote`), the unspecified IPv6 address
("must not be used as the destination address of IPv6 packets", RFC 4291 2.5.2) or the loopback one ("must never be sent outside of a
single node", RFC 4291 2.5.3). -/
def NoDestination : addresses.Address → Prop
  | .V4 octets => let a := (core.num.U32.from_be_bytes octets).val
      a / 2 ^ 24 = 0 ∨ a / 2 ^ 24 = 127
  | .V6 octets => (core.num.U128.from_be_bytes octets).val ≤ 1

/-- An ephemeral port (RFC 6335 6). -/
def Ephemeral (port : U16) : Prop := 49152 ≤ port.val

/-- The source a send asks for: the address it names, or the one its socket is bound to; `none` leaves it to the host. The unspecified
address names none. For IPv4 the host then chooses, whatever the socket is bound to (Linux v6.12, `ip_cmsg_send` in
net/ipv4/ip_sockglue.c and `udp_sendmsg` in net/ipv4/udp.c), but by the permission 0.0.0.0 is the source. For IPv6, "if an address is
currently bound to the socket, it is used as the source address" (RFC 3542 6.2). -/
def Program.asksSource (g : Program) (h : sockets.UdpHandle) (to_ : sockets.udp.UdpTo) : Option addresses.Address :=
  match to_.«local» with
  | none => g.bound h
  | some a => if valueOf a ≠ 0 then some a else if isV6 a then g.bound h else if g.permitted h then some a else none

section

variable (o : Offsets) (s : Settings) (r : Records) (g : Program) (addressing : iface.Addressing)

/-! ## Addresses under test -/

/-- IP's state, as its record gives it. -/
def IpNow (P : IpEvolvedState → Prop) : Prop := ∃ st, ControlRun s.ip (ipStart s) r.ipLog st ∧ P st

/-- The host does not hold this address, or not yet. -/
def NotHeld (a : List UInt8) : Prop :=
  IpNow s r fun st => (if a.length = 16 then (st.hostConfig s.ip).own6 a else (st.hostConfig s.ip).local4 a) = false

/-- A packet to `to_` stays inside the host at `now` (`IpEvolvedState.Keeps`). -/
def StaysHere (now : Nat) (to_ : List UInt8) : Prop := IpNow s r fun st => st.Keeps s.ip (s.medium = .Ip) now to_

/-- The interface was given the IPv6 address, and the host does not have it yet: "An address on which
the Duplicate Address Detection procedure is applied is said to be tentative until the procedure
has completed successfully" (RFC 4862 5.4). -/
def Tentative (a : addresses.Address) : Prop :=
  isV6 a = true ∧ HoldsNow addressing a ∧ NotHeld s r (RfcFormIpReading.ipAddrOf a)

/-- The source for a packet to `remote`: an address of the interface in the family of `remote` that the
host has, for IPv4 one on its network when there is one, and none only when the interface has none, or
for IPv6 when the host does not have those it was given: "A tentative address is not considered "assigned to an
interface"" (RFC 4862 5.4). -/
def SourceFor (remote : addresses.Address) : Option addresses.Address → Prop
  | none => ∀ c ∈ heldBy addressing (isV6 remote), isV6 remote = true ∧ NotHeld s r (FictionetSpec.Ip.natBytes 16 c.1)
  | some a => isV6 a = isV6 remote ∧ HoldsNow addressing a ∧ ¬ Tentative s r addressing a ∧
      (isV6 remote = false → OnNetwork addressing remote →
        ∃ c ∈ heldBy addressing false, c.1 = valueOf a ∧ Shares false c (valueOf remote))

/-! ## Next hops -/

def pathOf (from_ to_ : List UInt8) (tos : Nat) : PathKey := ⟨to_.length = 16, from_, to_, tos⟩

/-- `remote` is on a network of the interface for packets from `source`: over IPv4 on that of `source` itself ("If the IP
destination address bits extracted by the address mask match the IP source address bits extracted by the same mask, then
the destination is on the corresponding connected network", RFC 1122 3.3.1.1), over IPv6 on any (RFC 4861 5.2: "a longest
prefix match against the Prefix List"). -/
def OnNetworkFrom (addressing : iface.Addressing) (source remote : addresses.Address) : Prop :=
  ∃ c ∈ heldBy addressing (isV6 remote), (isV6 remote = false → c.1 = valueOf source) ∧
    Shares (isV6 remote) c (valueOf remote)

/-- `hop` is where a packet of this path goes first, on the link. One that stays inside the host has no such hop. -/
def GoesTo (now : Nat) (path : PathKey) (hop : List UInt8) : Prop :=
  IpNow s r fun st => ¬ st.Keeps s.ip (s.medium = .Ip) now path.destination ∧
    OrderedFirstHopWithStatic (st.hostConfig s.ip) st.tried4 st.routes6 st.q.paths now path hop

/-- IP has nowhere to send a packet from `source` to `remote`: it is on no network of the interface, and no route leads
there, whatever the type of service. -/
def NoWay (now : Nat) (source remote : addresses.Address) : Prop :=
  ¬ OnNetworkFrom addressing source remote ∧ IpNow s r fun st => ∀ (tos : U8) hop,
    ¬ OrderedFirstHopWithStatic (st.hostConfig s.ip) st.tried4 st.routes6 st.q.paths now
      (pathOf (RfcFormIpReading.ipAddrOf source) (RfcFormIpReading.ipAddrOf remote) tos.val) hop

/-- In IP's state `st` a UDP datagram from `source` to `remote` has a first hop at `now`. Its type of service is 0, and is so when
IP takes it (`AsksIp`): a program can't set another for UDP. An IPv4 source that the host has only through `any_ip`, by a route
of its own that stands at `now`, counts as an address of the host without a mask (`takenFrom4`): from it every address on a
network of the host is reached without a router. Linux looks up a way from such a source too, which a socket with
`IP_TRANSPARENT` may name (v6.12, `ip_route_output_key_hash_rcu` in net/ipv4/route.c). -/
def HasWay (now : Nat) (source remote : addresses.Address) (st : IpEvolvedState) : Prop :=
  ∃ clock : U64, clock.val = now ∧ ∃ hop,
    let host := match source, remote with
      | .V4 a, .V4 b => hostConfigTaking (st.hostConfig s.ip)
          (st.takenFrom4 clock (core.num.U32.from_be_bytes a) (core.num.U32.from_be_bytes b))
      | _, _ => st.hostConfig s.ip
    OrderedFirstHopWithStatic host st.tried4 st.routes6 st.q.paths now
      (pathOf (RfcFormIpReading.ipAddrOf source) (RfcFormIpReading.ipAddrOf remote) 0) hop

/-! ## Sockets -/

/-- The places for TCP sockets: those of the start, and up to the last one that memory was put in since. -/
def tcpPlacesNow : Nat :=
  (r.tcpLog.filterMap fun
    | .settleClean row (some _) | .settleFlush row _ _ (some _) | .settleWaits row _ => some (row + 1)
    | _ => none).foldl max s.tcpPlaces

/-- The place for a TCP socket is taken: by a socket the program has, by the connection of one
it gave up that is not over, or because it was given out as often as a handle can count. -/
def TcpPlaceTaken (row : U32) : Prop :=
  (∃ h ∈ g.tcps, h.row = row) ∨ (∃ x ∈ g.leaving, x.1 = row) ∨ U32.max ≤ g.tcpRows.count row

/-- `memory` is enough for a socket with `buffers`: each of its two buffers is no smaller, and it holds as many runs of early
data as the program asked for. A program that named no number takes any. -/
def TcpHolds (buffers : sockets.layout.TcpBuffers) (memory : RowPlaces) : Prop :=
  buffers.receive_bytes ≤ memory.receive_bytes ∧ buffers.send_bytes ≤ memory.send_bytes ∧
    ∀ runs, buffers.early_runs = some runs → runs ≤ memory.early_runs

/-- The place `row` has memory of the size `memory` for a new TCP socket with `buffers`: of the size asked for, or, when places
keep what they came with, its own, which is enough. -/
def TcpMemoryAt (row : U32) (buffers : sockets.layout.TcpBuffers) (memory : RowPlaces) : Prop :=
  if s.tcpAtOpen then ∃ places, sockets.layout.TcpPlaces.at_open buffers = ok places ∧ memory = memoryPlaces places
  else memory = placeMemory s r row ∧ TcpHolds buffers memory

/-- Why there is no place for a new TCP socket with `buffers`. `denied` is what the storage refused in the call. -/
inductive NoTcpPlace (denied : Denied → Prop) (buffers : sockets.layout.TcpBuffers) : Prop where
  /-- Each place is taken or its memory is not enough. Where places can be made, the storage refused one more, or a handle could
  not name it. -/
  | taken (all : ∀ row : U32, row.val < tcpPlacesNow s r → TcpPlaceTaken g row ∨ ¬ ∃ memory, TcpMemoryAt s r row buffers memory)
      (stays : s.tcpAtOpen = true → denied .place ∨ U32.max < tcpPlacesNow s r)
  /-- Places take their memory from the storage, and it refused what was asked for. -/
  | memory (atOpen : s.tcpAtOpen = true) (places : sockets.layout.TcpPlaces) (asked : sockets.layout.TcpPlaces.at_open buffers = ok places)
      (no : denied (.buffers places))
  /-- No socket can have such buffers. -/
  | misfit (no : TcpMisfit buffers)

/-- The accepted datagrams of a slot that have not ended, each with its number, in order. -/
def waiting (slot : Usize) : List (Nat × Datagram) :=
  ((acceptedIn r.udpLog).zipIdx.map fun x => (x.2, x.1)).filter fun x =>
    x.2.slot = slot ∧ x.1 ∉ r.ended.map Prod.fst

/-- How many places UDP made since the start, each at an event of its own. -/
def Records.udpMade : Nat := UdpLayerTop.rowsMade r.udpRun

/-- The places for UDP sockets: those of the start, and those made since. -/
def udpPlacesNow : Nat := s.udpPlaces + r.udpMade

/-- The place for a UDP socket is taken: by a socket the program has, by a queued datagram of one
it closed, or for good. -/
def UdpPlaceTaken (row : U32) : Prop :=
  (∃ h ∈ g.udps, h.row = row) ∨ (∃ slot : Usize, slot.val = row.val ∧ waiting r slot ≠ []) ∨
    U32.max ≤ g.udpRows.count row

/-- The place `row` has the queues `sizes` for a new UDP socket: those asked for, or, when places keep what they came
with, its own, which are no smaller. -/
def UdpQueuesAt (row : U32) (buffers : sockets.layout.UdpBuffers) (sizes : fictionet_layer_udp.memory.QueueSizes) : Prop :=
  if s.udpAtOpen then sizes = ⟨buffers.datagrams, buffers.bytes⟩
  else sizes = s.udpQueues row.val ∧ buffers.datagrams.val ≤ sizes.entries.val ∧ buffers.bytes.val ≤ sizes.payload_bytes.val

/-- A UDP socket can have queues of this size: they hold a datagram, and one of 1452 octets if it is alone. -/
def UdpBuffersFit (buffers : sockets.layout.UdpBuffers) : Prop :=
  0 < buffers.datagrams.val ∧ buffers.datagrams.val ≤ Usize.max / 2 ∧
    1452 ≤ buffers.bytes.val ∧ buffers.bytes.val ≤ Usize.max / 2

/-- Why there is no place for a UDP socket with the queues asked for. `denied` is what the storage refused in the call. -/
inductive NoUdpPlace (denied : Denied → Prop) (buffers : sockets.layout.UdpBuffers) : Prop where
  /-- Each place is taken or has smaller queues. Where places can be made, the storage refused one more, or a handle
  could not name it. -/
  | taken (all : ∀ row : U32, row.val < udpPlacesNow s r →
        UdpPlaceTaken r g row ∨ ¬ ∃ sizes, UdpQueuesAt s row buffers sizes)
      (stays : s.udpAtOpen = true → denied .place ∨ U32.max < udpPlacesNow s r)
  /-- Places take their queues from the storage, and it refused what was asked for. -/
  | memory (atOpen : s.udpAtOpen = true) (fit : UdpBuffersFit buffers)
      (no : denied (.queues ⟨buffers.datagrams, buffers.bytes⟩))
  /-- No socket can have such queues. -/
  | misfit (no : ¬ UdpBuffersFit buffers)

/-- The queues of the socket on the place `row` have the octets of `sizes` after the run of UDP. By them `rfc/udp` judges
it (`UdpLayerTop.octets_of_run`). -/
def UdpSizesInForce (row : U32) (sizes : fictionet_layer_udp.memory.QueueSizes) : Prop :=
  (UdpLayerTop.octetsNow s.udpFacts.sockets r.udpRun)[row.val]? = some sizes.payload_bytes.val

/-! ## TCP -/

/-- An OPEN began the connection `nm`, it has not ended, and nothing aborted it. An ABORT is its end at once: "Delete the
TCB, enter CLOSED state, and return" (RFC 9293 3.10.5). -/
def StillOpen (nm : TcpName) (P : Inc fictionet_interface_datagrams.IcmpMessage →
    List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage) → Prop) : Prop :=
  ConnectionNow o s r nm fun c log => connectionLive c.agreed (entries log) c.start.isReopened = true ∧
    (entries log).any Entry.abortCall = false ∧ P c log

/-- The socket has a connection that is not over. -/
def HasConnection (h : sockets.TcpHandle) : Prop :=
  ∃ nm, g.nm h = some nm ∧ StillOpen o s r nm fun _ _ => True

/-- The reset of the connection that the socket had and aborted has not gone, and the host holds as many other resets as it
has places for. -/
def NoRoomForReset (h : sockets.TcpHandle) : Prop :=
  ∃ nm st, g.nm h = some nm ∧ owedState (TcpLayerTopJoin.project r.tcpLog) = some st ∧
    (∃ reset, (tcpNameId nm, reset) ∈ st.aborts) ∧ s.tcp.resets.val ≤ st.replies.length

def UserCall.gotName : UserCall → Bool
  | .opened .. => true
  | _ => false

/-- The host has no name left for a new connection: as many OPENs got one as a `TcpName` can count, and none comes back
(`NoRoom` of `LayerTcpAcceptance`). "If there is no room to create a new connection, return "error: insufficient resources""
(RFC 9293 3.10.1). -/
def NamesUsed (r : Records) : Prop :=
  U64.max ≤ (userCalls r.tcpEvents).countP UserCall.gotName

inductive ListenRefused (h : sockets.TcpHandle) (at_ : sockets.ListenEndpoint) : sockets.tcp.ListenError → Prop where
  | handle (unknown : h ∉ g.tcps) : ListenRefused h at_ .InvalidHandle
  | port (zero : at_.port = 0#u16) : ListenRefused h at_ .Unaddressable
  | busy (has : HasConnection o s r g h) : ListenRefused h at_ .InvalidState
  /-- "If there is no room to create a new connection, return "error: insufficient resources"" (RFC 9293 3.10.1). -/
  | reset (full : NoRoomForReset s r g h) : ListenRefused h at_ .InvalidState
  | names (used : NamesUsed r) : ListenRefused h at_ .InvalidState

/-- The pair is between this port of the host and `remote`. -/
def PairTo (pair : Lookup.Pair AddressesRoutes.Address) (remote : addresses.Endpoint) (port : U16) : Prop :=
  pair.localSocket.port.toNat = port.val ∧ pair.remoteSocket.port.toNat = remote.port.val ∧
  (match pair.remoteSocket.address with
    | .v4 a => isV6 remote.address = false ∧ a.toNat = valueOf remote.address
    | .v6 a => isV6 remote.address = true ∧ a.toNat = valueOf remote.address)

/-- A connection of the host, not over, has these ends. -/
def EndsTaken (remote : addresses.Endpoint) (port : U16) : Prop :=
  ∃ nm, StillOpen o s r nm fun c _ => PairTo c.pair remote port

/-- A SYN,ACK with a cookie (RFC 4987 3.6), the answer to a SYN from `remote` to the port, has not gone. -/
def CookieWaits (remote : addresses.Endpoint) (port : U16) : Prop :=
  ∃ st, owedState (TcpLayerTopJoin.project r.tcpLog) = some st ∧ ∃ q ∈ st.replies, q.syn = true ∧ PairTo q.pair remote port

/-- A reset goes before a SYN between the same two sockets. The resets not sent yet of the connection that the socket had
and aborted, and of other aborted connections between the port and `remote`, do not all fit in the places the host has for
resets. -/
def NoRoomForResets (h : sockets.TcpHandle) (remote : addresses.Endpoint) (port : U16) : Prop :=
  ∃ st, owedState (TcpLayerTopJoin.project r.tcpLog) = some st ∧ ∃ first : List (Nat × QueuedReply),
    first.Sublist st.aborts ∧ (∀ a ∈ first, (∃ nm, g.nm h = some nm ∧ a.1 = tcpNameId nm) ∨ PairTo a.2.pair remote port) ∧
    s.tcp.resets.val < st.replies.length + first.length

/-- `now`: the time of the call, in milliseconds. -/
inductive ConnectRefused (now : Nat) (h : sockets.TcpHandle) (remote : addresses.Endpoint) (from_ : sockets.ListenEndpoint) :
    sockets.tcp.ConnectError → Prop where
  | handle (unknown : h ∉ g.tcps) : ConnectRefused now h remote from_ .InvalidHandle
  /-- It has a connection past LISTEN: "error: connection already exists" (RFC 9293 3.10.1). -/
  | busy (nm : TcpName) (has : g.nm h = some nm) (live : StillOpen o s r nm fun _ log =>
      pastListen log = true) : ConnectRefused now h remote from_ .InvalidState
  /-- The port asked for, or every one it could draw, is in use to that remote, or the host's SYN,ACK with a cookie from
  it to that remote has not left. The RFC asks for no refusal in the second case: it is this host's own
  (`rfc/tcp/DEVIATIONS.md`). -/
  | ends (taken : ∀ port : U16, (if from_.port = 0#u16 then Ephemeral port else port = from_.port) →
      EndsTaken o s r remote port ∨ CookieWaits r remote port) : ConnectRefused now h remote from_ .InvalidState
  /-- "If there is no room to create a new connection, return "error: insufficient resources"" (RFC 9293 3.10.1). -/
  | resets (port : U16) (asked : if from_.port = 0#u16 then Ephemeral port else port = from_.port)
      (full : NoRoomForResets s r g h remote port) : ConnectRefused now h remote from_ .InvalidState
  | names (used : NamesUsed r) : ConnectRefused now h remote from_ .InvalidState
  | remote (bad : NoRemote remote.address ∨ DirectedBroadcast addressing remote.address ∨ remote.port = 0#u16) :
      ConnectRefused now h remote from_ .Unaddressable
  | source (bad : ∃ a, from_.address = some a ∧ (Unspecified a ∨ isV6 a ≠ isV6 remote.address)) :
      ConnectRefused now h remote from_ .Unaddressable
  | noSource (unnamed : from_.address = none) (none_ : SourceFor s r addressing remote.address none) :
      ConnectRefused now h remote from_ .Unaddressable
  /-- "IPv6 requires that every link in the Internet have an MTU of 1280 octets or greater"
  (RFC 8200 5). -/
  | narrow (v6 : isV6 remote.address = true) (small : s.mtu.val < 1280) : ConnectRefused now h remote from_ .Unaddressable
  /-- There is no way from the address asked for, or from one the host takes for the remote. Linux answers `ENETUNREACH`. -/
  | noRoute (source : addresses.Address)
      (chosen : from_.address = some source ∨ from_.address = none ∧ SourceFor s r addressing remote.address (some source))
      (none_ : NoWay s r addressing now source remote.address) :
      ConnectRefused now h remote from_ .Unaddressable

/-- The socket has no connection that takes data. -/
def TakesNoData (h : sockets.TcpHandle) : Prop :=
  ∀ nm, g.nm h = some nm → ConnectionNow o s r nm fun _ log => ¬ takesData log

/-- The send buffer is full: it holds the octets written and not acknowledged. -/
def BufferFull (h : sockets.TcpHandle) : Prop :=
  ∃ nm, g.nm h = some nm ∧ ConnectionNow o s r nm fun c log =>
    (connectionMemory s r nm).send_bytes.val + ackedStreamOffset c.agreed (proj (entries log)) ≤ written (entries log)

/-- The connection can number no more octets: TCP counts what was acknowledged in 2^62 positions and keeps three cycles
of the sequence numbers free (`SendAnswer` of `LayerTcpAcceptance`). -/
def PositionsUsed (h : sockets.TcpHandle) : Prop :=
  ∃ nm, g.nm h = some nm ∧ ConnectionNow o s r nm fun c log =>
    2 ^ 62 - 3 * 2 ^ 32 - 4 ≤ ackedStreamOffset c.agreed (proj (entries log)) + (connectionMemory s r nm).send_bytes.val

/-- Which reason a send may have; `count` is what was said written, if it was. -/
inductive SendRefused (h : sockets.TcpHandle) (count : Option Usize) : sockets.tcp.SendError → Prop where
  | handle (unknown : h ∉ g.tcps) : SendRefused h count .InvalidHandle
  | state (no : TakesNoData o s r g h) : SendRefused h count .InvalidState
  /-- "If there is no room to queue the request, respond with "error: insufficient resources"" (RFC 9293 3.10.2). -/
  | positions (no : PositionsUsed o s r g h) : SendRefused h count .InvalidState
  | full (no : BufferFull o s r g h) (room : count = none) : SendRefused h count .WouldBlock
  | count (n : Usize) (said : count = some n) (more : (g.room h).length < n.val) : SendRefused h count .InvalidCount

/-- What the end of a connection reads as. -/
def endOf : sockets.tcp.RecvError → TcpError → Prop
  | .Finished, .ConnectionClosing | .Reset, .ConnectionReset | .Refused, .ConnectionRefused
  | .TimedOut, .ConnectionTimedOut => True
  | .InvalidState, e => e ≠ .InsufficientResources ∧ e ≠ .ConnectionClosing ∧ e ≠ .ConnectionReset ∧ e ≠ .ConnectionRefused ∧ e ≠ .ConnectionTimedOut
  | _, _ => False

/-- The connection of the handle may still give octets, and has none now: it is not over, the peer's
FIN did not come, and the program saw none that it did not take. -/
def NoneYet (h : sockets.TcpHandle) (nm : TcpName) : Prop :=
  g.shown h = [] ∧ NoneWaits o s r nm ∧ ConnectionNow o s r nm fun c log =>
    ended (proj (entries log)) = false ∧ peerFinSeq c.agreed (proj (entries log)) = none

/-- Which reason a read may have; `count` is what was said read, if it was. -/
inductive ReceiveRefused (h : sockets.TcpHandle) (count : Option Usize) : sockets.tcp.RecvError → Prop where
  | handle (unknown : h ∉ g.tcps) : ReceiveRefused h count .InvalidHandle
  | never (no : g.nm h = none) : ReceiveRefused h count .InvalidState
  /-- It listens: a connection to read from is still to come (Linux: `ENOTCONN`). -/
  | listens (waits : TcpStateNow o s r g h .Listen) : ReceiveRefused h count .InvalidState
  /-- TCP's record gives this end, after all that was received was read. -/
  | over (e : sockets.tcp.RecvError) (nm : TcpName) (why : TcpError) (has : g.nm h = some nm) (none_ : NoneWaits o s r nm)
      (gives : ∃ n : Usize, 0 < n.val ∧ Answers o s r nm n (.Refused why) []) (reads : endOf e why) : ReceiveRefused h count e
  | none_ (nm : TcpName) (has : g.nm h = some nm) (no : NoneYet o s r g h nm) : ReceiveRefused h count .WouldBlock
  | count (n : Usize) (said : count = some n) (more : ∀ nm, g.nm h = some nm →
      ∀ octets : List U8, octets.length = n.val → ¬ Receivable o s r nm octets ∨ ¬ octets <+: g.shown h) :
      ReceiveRefused h count .InvalidCount

/-! ## UDP -/

inductive BindRefused (h : sockets.UdpHandle) (at_ : sockets.ListenEndpoint) : sockets.udp.BindError → Prop where
  | handle (unknown : h ∉ g.udps) : BindRefused h at_ .InvalidHandle
  | bound (has : (g.port h).isSome) : BindRefused h at_ .InvalidState
  /-- Another socket holds the port for the address. -/
  | inUse (other : sockets.UdpHandle) (slot : Usize) (held : g.port other = some (slot, at_.port))
      (overlaps : at_.address = none ∨ g.bound other = none ∨ g.bound other = at_.address) : BindRefused h at_ .InUse
  | notLocal (a : addresses.Address) (named : at_.address = some a) (no : ¬ HoldsNow addressing a ∨ Tentative s r addressing a) :
      BindRefused h at_ .NotLocal
  | noPort (unnamed : at_.port = 0#u16)
      (taken : ∀ port, Ephemeral port → ∃ other slot, g.port other = some (slot, port)) : BindRefused h at_ .Unaddressable

/-- The octets of UDP's header and IP's. -/
def headers (v6 : Bool) : Nat := if v6 then 48 else 28

/-- A datagram of `len` octets is longer than any that the host in `st` receives. -/
def MoreThanReceived (v6 : Bool) (len : Nat) (st : IpEvolvedState) : Prop := hostTakes s.ip st v6 < headers v6 + len

/-- The path takes no datagram of this length whole. -/
def PathTakesLess (from_ to_ : addresses.Address) (len : Nat) : Prop :=
  ∃ st, Machines.Rfc.Runs (ipStart s) (IpNativeRoutedStep s.ip) r.ipLog st ∧
    pathTakes s.ip st ⟨isV6 to_, RfcFormIpReading.ipAddrOf from_, RfcFormIpReading.ipAddrOf to_, 0⟩ < headers (isV6 to_) + len

/-- The IP options that the socket gives a datagram now. -/
def Program.optionsNow (g : Program) (h : sockets.UdpHandle) : List U8 := ipOptionOctets (g.udpOptions h).ip_options

/-- `now`: the time of the call, in milliseconds. `len`: the octets of the datagram's IP options and its data. -/
inductive DatagramRefused (now : Nat) (h : sockets.UdpHandle) (len : Nat) (to_ : sockets.udp.UdpTo) :
    sockets.udp.UdpSendError → Prop where
  | handle (unknown : h ∉ g.udps) : DatagramRefused now h len to_ .InvalidHandle
  | unbound (no : g.port h = none) : DatagramRefused now h len to_ .Unaddressable
  | remote (bad : NoDestination to_.remote.address ∨ to_.remote.port = 0#u16) : DatagramRefused now h len to_ .Unaddressable
  | source (a : addresses.Address) (named : to_.«local» = some a ∨ g.bound h = some a)
      (bad : isV6 a ≠ isV6 to_.remote.address ∨ Unspecified a ∨ ¬ HoldsNow addressing a ∨ Tentative s r addressing a) :
      DatagramRefused now h len to_ .Unaddressable
  /-- The interface has no address of the family, or for IPv6 the host does not have those it was given: "A tentative
  address is not considered "assigned to an interface"" (RFC 4862 5.4). -/
  | noSource (none_ : ∀ c ∈ heldBy addressing (isV6 to_.remote.address), isV6 to_.remote.address = true ∧
      NotHeld s r (FictionetSpec.Ip.natBytes 16 c.1)) : DatagramRefused now h len to_ .Unaddressable
  /-- The socket's IP options are those of IPv4 (RFC 791 3.1), and no datagram goes without them unasked. -/
  | options (v6 : isV6 to_.remote.address = true) (set : g.optionsNow h ≠ []) : DatagramRefused now h len to_ .Unaddressable
  /-- IPv6 does not run on the link: "IPv6 requires that every link in the Internet have an MTU of
  1280 octets or greater" (RFC 8200 5). -/
  | narrow (v6 : isV6 to_.remote.address = true) (small : s.mtu.val < 1280) : DatagramRefused now h len to_ .Unaddressable
  /-- The datagram has no first hop from the source it asks for, or from one the host takes for the remote: the opposite of
  `QueuedAs.way`. Linux answers `ENETUNREACH`. Where the host may take more than one source and only some have a first hop, both
  answers are allowed: from 169.254.0.0/16 a datagram goes to the link without a router (RFC 3927 2.7). -/
  | noRoute (source : addresses.Address)
      (chosen : g.asksSource h to_ = some source ∨
        g.asksSource h to_ = none ∧ SourceFor s r addressing to_.remote.address (some source))
      (none_ : IpNow s r fun st => ¬ HasWay s now source to_.remote.address st) : DatagramRefused now h len to_ .Unaddressable
  /-- It goes on the link, which takes less. -/
  | large (leaves : ¬ StaysHere s r now (RfcFormIpReading.ipAddrOf to_.remote.address))
      (more : s.mtu.val < headers (isV6 to_.remote.address) + len ∨ 65535 < headers (isV6 to_.remote.address) + len) :
      DatagramRefused now h len to_ .TooLarge
  /-- It is for the host itself, which receives less. -/
  | toItself (stays : StaysHere s r now (RfcFormIpReading.ipAddrOf to_.remote.address))
      (more : IpNow s r (MoreThanReceived s (isV6 to_.remote.address) len) ∨ 65535 < headers (isV6 to_.remote.address) + len) :
      DatagramRefused now h len to_ .TooLarge
  /-- The datagram may not be fragmented, goes on the link, and the path is known to take less (RFC 1191 6.1). -/
  | whole (asked : (g.udpOptions h).df_mode = .Do) (leaves : ¬ StaysHere s r now (RfcFormIpReading.ipAddrOf to_.remote.address))
      (from_ : addresses.Address)
      (less : PathTakesLess s r from_ to_.remote.address len) : DatagramRefused now h len to_ .TooLarge
  /-- The socket's own queue has fewer octets, so there is no room for it later either. -/
  | never (longer : (g.udpQueues h).payload_bytes.val < len) : DatagramRefused now h len to_ .TooLarge
  /-- The socket's own queue has as many octets, but it holds as many datagrams as it can, or no run of octets as long as this
  one is free: one is, when twice as many are. -/
  | full (slot : Usize) (port : U16) (at_ : g.port h = some (slot, port)) (fits : len ≤ (g.udpQueues h).payload_bytes.val)
      (no : (g.udpQueues h).entries.val ≤ (waiting r slot).length ∨
        (waiting r slot ≠ [] ∧
          (g.udpQueues h).payload_bytes.val <
            ((waiting r slot).map fun x => x.2.options.length + x.2.data.length).sum + 2 * len)) :
      DatagramRefused now h len to_ .WouldBlock

/-- Which reason `send_written` may have at `now`. -/
inductive WrittenRefused (now : Nat) (h : sockets.UdpHandle) : sockets.udp.UdpSendError → Prop where
  | handle (unknown : h ∉ g.udps) : WrittenRefused now h .InvalidHandle
  /-- No datagram was placed, or the queue moved since. -/
  | none_ (no : g.draft h = none ∨ g.drafted h < r.ended.length) : WrittenRefused now h .InvalidCount
  /-- The host, the path or the socket's options changed since the datagram was placed, and it is refused now for a reason a send at this
  moment may have, but want of room: "When a host sends a UDP datagram, the source address MUST be (one of) the IP address(es) of the
  host" (RFC 1122 4.1.3.6). -/
  | judged (options data : List U8) (to_ : sockets.udp.UdpTo) (placed : g.draft h = some (options, data, to_))
      {e : sockets.udp.UdpSendError} (why : DatagramRefused s r g addressing now h (options.length + data.length) to_ e)
      (room : e ≠ .WouldBlock) : WrittenRefused now h e

inductive ReadRefused (h : sockets.UdpHandle) (most : Nat) : sockets.udp.UdpRecvError → Prop where
  | handle (unknown : h ∉ g.udps) : ReadRefused h most .InvalidHandle
  | none_ (no : ∀ slot port, g.port h = some (slot, port) →
        ∀ octets options from_, ¬ ReceivableDatagram s r slot octets options from_) :
      ReadRefused h most .WouldBlock
  | short (slot : Usize) (port : U16) (at_ : g.port h = some (slot, port)) (octets options : List U8)
      (from_ : sockets.udp.UdpTo) (next : ReceivableDatagram s r slot octets options from_)
      (more : most < octets.length) : ReadRefused h most .Truncated

end

end StackAccept
