import ClockEnd
import StackProofs.Acceptance.NewOptions
import StackProofs.Acceptance.Rules
import StackProofs.Acceptance.Wire

/-! # What a program knows, and what TCP's record says of its connection

`Program` is what a program knows from its own calls and their answers alone: which
connection each handle opened, the octets it wrote where it was told to, the octets it
was shown and has not taken, and the options it set. It also keeps what the text needs of the
past: the frames that went out, the connections dialled, the places given up, and the errors
that came and were not taken. The proofs do not choose any of it: `TellsTcp`, `TellsUdp` and
`Program.after` say how each call changes it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpSetting TcpHopLimit TcpError)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- A connection the program dialled, with what was then: the clock, in microseconds, how many frames
had gone out and come in, and how long Link's record was. -/
structure Dial extends Flow where
  handle : sockets.TcpHandle
  nm : TcpName
  now : Int
  sent : Nat
  got : Nat
  link : Nat

/-- How the connection of a handle ended, as far as the program can tell: it closed or aborted it, or
the peer's reset came. -/
inductive Ending where
  | closing
  | aborted
  | reset

/-- What the program was shown of the next datagram of a UDP socket: its data with where it came from, and its IP
options. -/
structure NextDatagram where
  datagram : Option (List U8 × sockets.udp.UdpTo) := none
  options : Option (List U8) := none

/-- What the program is shown of the octets `options` that the IP header of a datagram had beyond its fixed part: "UDP
MUST pass any IP option that it receives from the IP layer transparently to the application layer" (RFC 1122 4.1.3.2). The
extension headers of IPv6 are no IP options. -/
def optionsFrom (from_ : sockets.udp.UdpTo) (options : List U8) : List U8 :=
  if isV6 from_.remote.address then [] else options

/-- What was shown is of the datagram with the data `octets`, the IP options `options` and the addresses `from_`. -/
def NextDatagram.Of (shown : NextDatagram) (octets options : List U8) (from_ : sockets.udp.UdpTo) : Prop :=
  (∀ d, shown.datagram = some d → d = (octets, from_)) ∧ ∀ o, shown.options = some o → o = optionsFrom from_ options

structure Program where
  /-- The TCP sockets it has: added and not yet given up. -/
  tcps : List sockets.TcpHandle := []
  /-- The one after it in the list of its listener. -/
  follows : sockets.TcpHandle → Option sockets.TcpHandle := fun _ => none
  /-- The connection it last opened on a handle. -/
  nm : sockets.TcpHandle → Option TcpName := fun _ => none
  /-- That OPEN was a LISTEN, on this. -/
  listens : sockets.TcpHandle → Option sockets.ListenEndpoint := fun _ => none
  /-- What it wrote in the room it was last given. -/
  room : sockets.TcpHandle → List U8 := fun _ => []
  /-- What the stack took from it to send since that OPEN. -/
  gave : sockets.TcpHandle → List U8 := fun _ => []
  /-- The window that came with the answer to the connection's SYN (`AnswerCame`), till the program sets
  options. -/
  answered : sockets.TcpHandle → Option Nat := fun _ => none
  /-- What it was shown of the stream and has not taken. -/
  shown : sockets.TcpHandle → List U8 := fun _ => []
  options : sockets.TcpHandle → sockets.tcp.TcpOptions := fun _ => newTcpOptions
  /-- The size of the memory the socket was opened with. -/
  tcpMemory : sockets.TcpHandle → RowPlaces := fun _ => ⟨0#usize, 0#usize, 0#usize, 0#usize⟩
  /-- The user timeout of that connection; once it is over, the one it had when it ended. -/
  timeout : sockets.TcpHandle → Option core.time.Duration := fun _ => none
  udps : List sockets.UdpHandle := []
  /-- The slot and the port a handle is bound to. -/
  port : sockets.UdpHandle → Option (Usize × U16) := fun _ => none
  /-- The address it is bound to, if it named one. -/
  bound : sockets.UdpHandle → Option addresses.Address := fun _ => none
  /-- The datagram it wrote where it was told to: the IP options that the socket had then, the data, and where it goes. -/
  draft : sockets.UdpHandle → Option (List U8 × List U8 × sockets.udp.UdpTo) := fun _ => none
  /-- How many datagrams had ended by then. -/
  drafted : sockets.UdpHandle → Nat := fun _ => 0
  /-- What it was shown of the next datagram and has not taken. -/
  next : sockets.UdpHandle → NextDatagram := fun _ => {}
  udpOptions : sockets.UdpHandle → sockets.udp.UdpOptions := fun _ => newUdpOptions
  /-- The sizes of each of the socket's two queues. -/
  udpQueues : sockets.UdpHandle → fictionet_layer_udp.memory.QueueSizes := fun _ => ⟨0#usize, 0#usize⟩
  /-- The connections it dialled and has not ended. -/
  dials : List Dial := []
  /-- The rows of the TCP sockets it gave up, each with its connection, till a poll finds that one
  over. -/
  leaving : List (U32 × TcpName) := []
  /-- The rows of all TCP and of all UDP sockets it was ever given. -/
  tcpRows : List U32 := []
  udpRows : List U32 := []
  /-- Every frame that went out and every one that came, each with the clock of its call. -/
  sent : List (Int × List U8) := []
  got : List (Int × List U8) := []
  /-- For every frame that came, the longest one the program took then, the addresses of the interface, and how many
  frames had gone out before the call it came in. -/
  under : List (Usize × iface.Addressing × Nat) := []
  /-- How many frames had gone out when it last set the hardware address. -/
  moved : Nat := 0
  /-- The end of the connection of a handle. -/
  over : sockets.TcpHandle → Option Ending := fun _ => none
  /-- The errors that came and were not taken yet. -/
  icmp : sockets.TcpHandle → Option fictionet_interface_datagrams.IcmpMessage := fun _ => none
  abandoned : sockets.TcpHandle → Nat := fun _ => 0
  udpError : sockets.UdpHandle → Option sockets.udp.UdpError := fun _ => none
  /-- The socket may send from 0.0.0.0. -/
  permitted : sockets.UdpHandle → Bool := fun _ => false
  /-- The datagrams that waited to go from 0.0.0.0 when that permission ended, by their numbers. -/
  stale : List Nat := []
  /-- It set routes, and no poll came since. -/
  routesSet : Bool := false
  /-- The clock of the last poll that sends, if the device took all it was given, fewer packets went inside the host than one
  poll has to send there (`InsideFull`), and nothing was done since. -/
  settledAt : Option Int := none
  /-- The polls that send since IP owed nothing. It owed nothing after a poll that sends, in which no frame came or went and the
  device refused none, and which did not end at the most packets that one poll has to send inside the host (`InsideFull`). Since
  then every other call left IP as it was (`LeavesIp`). `none` where the program can't say so. -/
  since : Option (List Step) := none
  /-- The longest frame it takes from the device. -/
  limit : Usize
  /-- The interface's clock, in microseconds. -/
  now : Int
  /-- The addresses of the interface: IPv6 (`true`) and IPv4, each with its prefix length. -/
  addrs : Bool → List (Nat × Nat) := fun _ => []
  /-- The addresses and the routes it gave the interface last. -/
  asked : List fictionet_core.addresses.Cidr := []
  routes : List fictionet_layer_ip.given.GivenRoute := []
  /-- The neighbours it named, each with its IPv4 address and its hardware address. -/
  named : List (Nat × List U8) := []
  /-- It holds every address there is (`any_ip`). -/
  anyIp : Bool := false
  /-- The groups it joined: IPv6 (`true`) and IPv4. -/
  groups : List (Bool × Nat) := []
  /-- The clock, in milliseconds, of every poll that sends, with the records after it. -/
  polledAt : List (Nat × Records) := []
  /-- The time in milliseconds that TCP has: that of the last poll that reached it. -/
  tcpNow : Nat := 0

noncomputable section

open Classical in
/-- `f` with `v` at `a`. -/
def put {A B : Type} (f : A → B) (a : A) (v : B) : A → B := fun x => if x = a then v else f x

open Classical in
/-- The program after an OPEN on `h` that made the connection `nm`. -/
def Program.opened (g : Program) (h : sockets.TcpHandle) (nm : TcpName) (listens : Option sockets.ListenEndpoint) : Program :=
  { g with
    nm := put g.nm h (some nm), listens := put g.listens h listens
    gave := put g.gave h [], answered := put g.answered h none
    room := put g.room h [], shown := put g.shown h []
    over := put g.over h none, timeout := put g.timeout h (g.options h).timeout
    dials := g.dials.filter (g.nm h ≠ some ·.nm), icmp := put g.icmp h none, abandoned := put g.abandoned h 0 }

open Classical in
/-- The program after it gave the TCP socket up. -/
def Program.withoutTcp (g : Program) (h : sockets.TcpHandle) : Program :=
  { g with
    tcps := g.tcps.filter (· ≠ h), nm := put g.nm h none, listens := put g.listens h none
    gave := put g.gave h [], answered := put g.answered h none
    room := put g.room h [], shown := put g.shown h [], options := put g.options h newTcpOptions
    over := put g.over h none
    dials := g.dials.filter (g.nm h ≠ some ·.nm), icmp := put g.icmp h none, abandoned := put g.abandoned h 0
    follows := put g.follows h none
    leaving := g.leaving ++ ((g.nm h).map (h.row, ·)).toList }

open Classical in
def Program.withoutUdp (g : Program) (h : sockets.UdpHandle) : Program :=
  { g with
    udps := g.udps.filter (· ≠ h), port := put g.port h none, bound := put g.bound h none, draft := put g.draft h none
    next := put g.next h {}, udpOptions := put g.udpOptions h newUdpOptions
    udpError := put g.udpError h none, permitted := put g.permitted h false }

open Classical in
/-- The program after it closed or aborted the connection on `h`: no SYN of its need go now, and
the room it was given is gone. -/
def Program.ending (g : Program) (h : sockets.TcpHandle) (how : Option Ending) : Program :=
  { g with
    room := put g.room h [], dials := g.dials.filter (g.nm h ≠ some ·.nm), over := put g.over h (how.orElse fun _ => g.over h) }

open Classical in
/-- The sockets of a list that begins with `first`, `most` at most. One the program no longer has ends it. -/
def Program.socketsFrom (g : Program) (first : Option sockets.TcpHandle) : Nat → List sockets.TcpHandle
  | 0 => []
  | most + 1 => first.elim [] fun h => h :: g.socketsFrom (if h ∈ g.tcps then g.follows h else none) most

/-- The sockets of a listener, the one that waited longest first. -/
def Program.socketsOf (g : Program) (listener : sockets.listener.Listening) : List sockets.TcpHandle :=
  g.socketsFrom listener.first listener.held.val

/-- The interface's addresses of one family, each with its prefix length. -/
def heldBy (addressing : iface.Addressing) (v6 : Bool) : List (Nat × Nat) :=
  if v6 then (addressing.v6.val.take addressing.n6.val).map fun c => (c.address.val, c.«prefix».val)
  else (addressing.v4.val.take addressing.n4.val).map fun c => (c.address.val, c.«prefix».val)

/-! ## What TCP's record says of a connection -/

variable {o : Offsets} {s : Settings}

/-- `a` has the values this host took from the peer's SYN: of an option that is there more than once the one it always
takes, and with crossed SYNs those of the initial one (`rfc/tcp/DEVIATIONS.md`, "Window Scale on a crossed SYN,ACK is not
taken"; Linux too). Without this a record would have a reading for each value the peer sent, and the host would be judged
by values it did not take. -/
def Took (o : Offsets) (a : Agreed) (tr : List Event) : Prop :=
  ∀ syn rest, peerSyns tr = syn :: rest →
    (syn.mssValues ≠ [] → a.sendMss = flooredMss (o.option syn.mssValues)) ∧
    (syn.wsValues ≠ [] → a.sndShift = effectiveShift (o.option syn.wsValues) ∨
      (a.sndShift = 0 ∧ (ourSyns tr).any (·.wsValues.isEmpty) = true))

/-- The RFC's reading of TCP's record gives the connection `nm` this log now: `P` holds
of the connection, its ends and what they agreed, and of its log. The record names the connection: of a
name it never had, the RFC's reading says nothing. -/
def ConnectionNow (o : Offsets) (s : Settings) (r : Records) (nm : TcpName)
    (P : Inc fictionet_interface_datagrams.IcmpMessage →
      List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage) → Prop) : Prop :=
  ∃ cs c log,
    let whole := toHostLog (TcpLayerTopJoin.project r.tcpLog)
    tcpNameId nm ∈ names whole ∧
    HostReads (tcpHost o (s.after r.tcpLog)) s.tcpKey 0 tcpEndpointConfig whole cs (s.cookieKey.map o.cookie) ∧
    current (cs (tcpNameId nm)) (subLog (tcpNameId nm) whole).length = some (c, log) ∧
    Took o c.agreed (proj (entries log)) ∧ P c log

/-- The memory of the connection `nm`. -/
def connectionMemory (s : Settings) (r : Records) (nm : TcpName) : RowPlaces := (s.after r.tcpLog).tcp.places (tcpNameId nm)

/-- The memory that is in the place `row` now: that of a name of the place which no connection has. TCP counts the names of a
place from 1 (`tcpNameId`). -/
def placeMemory (s : Settings) (r : Records) (row : U32) : RowPlaces := (s.after r.tcpLog).tcp.places (row.val * 2 ^ 64)

/-- The memory of the socket `h`: that of its connection, or while it has none that of its place. -/
def Program.memory (g : Program) (s : Settings) (r : Records) (h : sockets.TcpHandle) : RowPlaces :=
  (g.nm h).elim (placeMemory s r h.row) (connectionMemory s r)

/-- The user closed or aborted the connection. -/
def userEnded (log : List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage)) : Bool :=
  (entries log).any fun
    | .user _ .close | .user _ .abort | .user _ .release => true
    | _ => false

/-- The handshake is done (RFC 9293 3.10.7.4, "enter ESTABLISHED state"). -/
def handshakeDone (a : Agreed) (log : List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage)) : Bool :=
  established a (proj (entries log))

/-- The user asked for the connection itself, or the peer's SYN has come: it is past LISTEN. -/
def pastListen (log : List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage)) : Bool :=
  (peerSyn (proj (entries log))).isSome || (entries log).any fun
    | .user _ (.openActive _ _ _) => true
    | _ => false

/-- The connection takes data from its user: SYN-SENT and SYN-RECEIVED ("Queue the data for
transmission after entering ESTABLISHED state"), ESTABLISHED and CLOSE-WAIT (RFC 9293
3.10.2). -/
def takesData (log : List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage)) : Prop :=
  pastListen log = true ∧ ended (proj (entries log)) = false ∧ userEnded log = false

/-- The connection is over (`Except TIME-WAIT`): nothing more is sent or taken on it. -/
def Over (o : Offsets) (s : Settings) (r : Records) (nm : TcpName) : Prop :=
  ConnectionNow o s r nm fun _ log => ended (proj (entries log)) = true

/-- TCP owes a reset that has not gone. -/
def OwesReset (r : Records) : Prop :=
  ∃ st, owedState (TcpLayerTopJoin.project r.tcpLog) = some st ∧ st ≠ OwedState.empty

/-- TCP's rules allow this answer to a RECEIVE of `count` octets on `nm`, after what is on record. -/
def Answers (o : Offsets) (s : Settings) (r : Records) (nm : TcpName) (count : Usize)
    (answer : fictionet_interface_streams.tcp.TcpHostAnswer) (octets : List U8) : Prop :=
  ∃ steps data out, out.take octets.length = octets ∧
    Machines.Calls.Kept (tcpRules o s) TcpLayerTopJoin.tcpReadingWithSettle (r.tcpLog ++ steps)
      (r.tcpEvents ++ [.above (.call (.inl (.ReceiveRead nm count, data))), .up (.answer (.inl (answer, out)))])

/-- TCP's rules allow a RECEIVE on `nm` that gives exactly `octets`, after what is on
record: they are the next octets of the peer's stream. -/
def Receivable (o : Offsets) (s : Settings) (r : Records) (nm : TcpName) (octets : List U8) : Prop :=
  ∃ count : Usize, count.val = octets.length ∧ Answers o s r nm count (.Received count) octets

/-- No octet waits to be read. -/
def NoneWaits (o : Offsets) (s : Settings) (r : Records) (nm : TcpName) : Prop :=
  ∀ octets, octets ≠ [] → ¬ Receivable o s r nm octets

/-- UDP's rules allow a RECEIVE on the slot that gives this datagram: it is the next one. `options` as in
`UdpCall.received`. -/
def ReceivableDatagram (s : Settings) (r : Records) (slot : Usize) (octets options : List U8) (from_ : sockets.udp.UdpTo) :
    Prop :=
  ∃ steps items held, udpCalls items = [.received slot held octets options] ∧ items.length = 2 ∧
    held.datagram.addrs.src = from_.remote.address ∧ held.datagram.src_port.getD 0#u16 = from_.remote.port ∧
    some held.datagram.addrs.dst = from_.«local» ∧ held.datagram.data.val = octets.length ∧
    Machines.Calls.Kept (udpRules s) udpReading (r.udpRun ++ steps) (ordinaryIn r.udpLog ++ items)

/-! ## What the records say to the program without a call of its own -/

open Classical in
/-- The reports TCP handed up on the connection `nm`. -/
def reportsOn (nm : TcpName) (events : List TcpLayerTopJoin.LayerEvSettle) :
    List fictionet_interface_streams.tcp.TcpReport :=
  events.filterMap fun
    | .up (.record (.Report report)) | .up (.answer (.inr (.inr (.Up (.Report report))))) =>
      if report.«name» = nm then some report.report else none
    | _ => none

/-- The ICMP message of a report. -/
def icmpOf : fictionet_interface_streams.tcp.TcpReport → Option fictionet_interface_datagrams.IcmpMessage
  | .Icmp _ kind code => some { kind, code, rest := Std.Array.repeat 4#usize 0#u8 }
  | _ => none

def abandonedOf : fictionet_interface_streams.tcp.TcpReport → Nat
  | .Abandoned octets => octets.val
  | _ => 0

/-- The errors UDP handed up for the socket in `slot`: an ICMP error about a datagram it sent, or
the refusal of one it queued, by IP or by UDP itself. UDP refuses only one whose source is not the host's (`Finishes`). The socket
is told what IP answers a SEND of it, as "The application interface to UDP MUST provide the full services of the IP/transport
interface" (RFC 1122 4.1.4): an "error in arguments" (RFC 791 3.3). A failed address lookup reads as the ICMPv6 message that says
so (RFC 4861 7.2.2: "address unreachable", type 1 code 3). -/
def errorsOn (slot : Usize) (items : List UdpEv) : List sockets.udp.UdpError :=
  items.filterMap fun
    | .up (.record report) | .up (.answer (.inl (.inr (.pulled (.Up report))))) => match report with
      | .Icmp row _ e => if row = slot then some (.Icmp e.message) else none
      | .IpResult (some row) (.Refused why) =>
        if row = slot then some (match why with
          | .AddressUnreachable6 => .Icmp { kind := 1#u8, code := 3#u8, rest := Std.Array.repeat 4#usize 0#u8 }
          | why => .Refused why) else none
      | .Unsent row _ _ => if row = slot then some (.Refused .Arguments) else none
      | _ => none
    | _ => none

/-- A SYN of `d` that went out, with its time, its sequence number and its window, in order. -/
def SynOf (medium : fictionet_layer_link.Medium) (g : Program) (d : Dial) (at_ : Int) (seq window : Nat) : Prop :=
  ∃ frame, (at_, frame) ∈ g.sent.drop d.sent ∧ CarriesSyn medium frame d.toFlow seq ∧
    window = word (segmentIn (isV6 d.remote.address) (packetIn medium frame)) 14

/-- The interface holds the address. -/
def HoldsNow (addressing : iface.Addressing) (a : addresses.Address) : Prop :=
  ∃ c ∈ heldBy addressing (isV6 a), c.1 = valueOf a

def widthOf (v6 : Bool) : Nat := if v6 then 128 else 32

/-- `a` is on the network of the held address `c`. -/
def Shares (v6 : Bool) (c : Nat × Nat) (a : Nat) : Prop :=
  a / 2 ^ (widthOf v6 - c.2) = c.1 / 2 ^ (widthOf v6 - c.2)

/-- `a` is on a network of the interface: it needs no router. -/
def OnNetwork (addressing : iface.Addressing) (a : addresses.Address) : Prop :=
  ∃ c ∈ heldBy addressing (isV6 a), Shares (isV6 a) c (valueOf a)

/-- The broadcast address of a network the interface is on (RFC 1122 3.2.1.3 (d)); a prefix of 31
or 32 has none (RFC 3021). -/
def DirectedBroadcast (addressing : iface.Addressing) (a : addresses.Address) : Prop :=
  isV6 a = false ∧ ∃ c ∈ heldBy addressing false, c.2 < 31 ∧ Shares false c (valueOf a) ∧
    valueOf a % 2 ^ (32 - c.2) = 2 ^ (32 - c.2) - 1

/-- The host takes packets that the peer of `d` sends to it: it holds the address they go to, and the peer's is neither
one of its own nor the broadcast address of one of its networks or of the Link-Local prefix, 169.254.255.255 (RFC 3927 2.6.2;
"A host MUST silently discard an incoming datagram containing an IP source address that is invalid by the rules of this
section", RFC 1122 3.2.1.3). -/
def TakesFrom (addressing : iface.Addressing) (d : Dial) : Prop :=
  HoldsNow addressing d.source ∧ ¬ HoldsNow addressing d.remote.address ∧ ¬ DirectedBroadcast addressing d.remote.address ∧
    ¬ (isV6 d.remote.address = false ∧ valueOf d.remote.address = 0xA9FEFFFF)

/-- The clock in whole milliseconds. -/
def msOf (now : Int) : Nat := min (now.toNat / 1000) (U64.max - 1)

/-- By the event `e` a packet that is as `carries` says went inside the host, at the time of the dial `d` or later. No frame carries
it. -/
def SendsInside (s : Settings) (d : Dial) (carries : List U8 → Prop) (e : IpLayerTop.IpNativeRoutedEv) : Prop :=
  ∃ now ev taken f packet, e = .inHost now ev taken ∧ msOf d.now ≤ now ∧ IpLayerTop.ipEvolvedDown s.ip (.normal ev) = [.frame f] ∧
    f.bytes = RfcFormIpReading.ipWire packet ∧ carries packet

/-- A packet that is as `carries` says went inside the host, at the time of the dial `d` or later. -/
def WentInside (s : Settings) (r : Records) (d : Dial) (carries : List U8 → Prop) : Prop := ∃ e ∈ r.ipLog, SendsInside s d carries e

/-- The first frame since the dial, on bare IPv4, resets it, and came in this call. No SYN of the other end came inside the host
before IP took the frame: the remote address may have been the host's own for a time, and a socket there may have answered the SYN.
The handshake is over then, and the reset is judged by its sequence number: "If the RST bit is set and the sequence number is
outside the current receive window, silently drop the segment" (RFC 9293 3.10.7.4). Another segment inside does not matter: "if
neither of the SYN or RST bits is set, then drop the segment and return" (3.10.7.3), and after a reset the connection is over as
well. "Before" is the order of IP's record. That has no place for the dial, so a SYN inside in the millisecond of the dial counts
though it may have come before it. -/
def ResetCame (s : Settings) (g : Program) (step : Step) (r : Records) (d : Dial) : Prop :=
  s.medium = .Ip ∧ TakesFrom step.addressing d ∧ g.got.drop d.got = [] ∧
  ∃ at_ seq window frame more, SynOf s.medium g d at_ seq window ∧ step.read = frame :: more ∧
    frame.length ≤ min g.limit.val s.mtu.val ∧ ResetsSyn d.toFlow seq frame ∧
    ¬ ∃ before e after link, r.ipLog = before ++ e :: after ∧
      SendsInside s d (fun packet =>
        ComesBack packet d.toFlow ∧ octet (segmentIn (isV6 d.remote.address) packet) 13 / 2 % 2 = 1) e ∧
      .input (.ipv4 (RfcFormIpReading.ipWire frame) link) ∈ after.flatMap (IpLayerTop.ipNativeRoutedBelow s.ip)

/-- The frames since the dial, on bare IPv4, are the answer to its SYN and the first octets of the
stream, and the last came in this call. The SYN went out before the call in which its answer came: one that
comes sooner is refused ("If SEG.ACK =< ISS or SEG.ACK > SND.NXT, send a reset", RFC 9293 3.10.7.3). The octets
are what follows the 40 of the two headers. No packet of the other end came inside the host since the dial: else the
octets may be of a stream that this connection does not have. -/
def OctetsCame (s : Settings) (g : Program) (step : Step) (r : Records) (d : Dial) : Prop :=
  s.medium = .Ip ∧ step.read ≠ [] ∧ ¬ WentInside s r d (ComesBack · d.toFlow) ∧
  ∃ at_ seq window theirs answer data, (g.got.drop d.got).map Prod.snd ++ step.read = [answer, data] ∧
    let under := g.under.drop d.got ++ step.read.map fun _ => (g.limit, step.addressing, g.sent.length)
    (∃ first ∈ under.head?, SynOf s.medium { g with sent := g.sent.take first.2.2 } d at_ seq window) ∧
    (∀ x ∈ [answer, data].zip under, x.1.length ≤ min x.2.1.val s.mtu.val ∧ TakesFrom x.2.2.1 d) ∧
    AnswersSyn d.toFlow seq theirs answer ∧ FirstOctets d.toFlow seq theirs window data

/-- The one frame since the dial came in this call, and it is the peer's answer to the SYN over IPv4: a
SYN+ACK without options. On Ethernet it is padded, and goes to the station that the SYN came from. The peer
is on a network of the interface, and the program set the connection no time after which it ends. -/
def AnswerCame (s : Settings) (g : Program) (step : Step) (d : Dial) : Prop :=
  TakesFrom step.addressing d ∧ OnNetwork step.addressing d.remote.address ∧
  (g.options d.handle).timeout = none ∧ (g.options d.handle).keep_alive = none ∧ g.got.drop d.got = [] ∧
  ∃ syn ∈ g.sent.drop (max d.sent g.moved), ∃ seq theirs frame, CarriesSyn s.medium syn.2 d.toFlow seq ∧
    step.read = [frame] ∧ frame.length = frameOf s.medium 40 ∧
    frame.length ≤ min g.limit.val (linkHeader s.medium + s.mtu.val) ∧
    (s.medium = .Ethernet → word frame 12 = 0x0800 ∧ frame.take 6 = (syn.2.drop 6).take 6 ∧ octet frame 6 % 2 = 0) ∧
    AnswersSyn d.toFlow seq theirs ((packetIn s.medium frame).take 40)

/-- The groups after a call that joined or left one. -/
def groupsAfter (groups : List (Bool × Nat)) : ProgramCall → List (Bool × Nat)
  | .group (.join4 group) true => (false, group.val) :: groups.filter (· ≠ (false, group.val))
  | .group (.join6 group) true => (true, group.val) :: groups.filter (· ≠ (true, group.val))
  | .group (.leave4 group) true => groups.filter (· ≠ (false, group.val))
  | .group (.leave6 group) true => groups.filter (· ≠ (true, group.val))
  | _ => groups

/-- A packet of a transport went to an address of the host in this event of IP. One that went in fragments is one event. A message
of IP itself is none. -/
def SentInside : IpLayerTop.IpNativeRoutedEv → Prop
  | .inHost _ (.send4 _ _ _ _ frames _) _ | .inHost _ (.send6 _ _ frames _) _ => frames ≠ []
  | _ => False

open Classical in
/-- The poll that added `more` sent as many packets of the transports inside the host as one poll has to: 64. Two sockets of one
host may answer each other without end, so a poll has to stop, and no RFC says where. In Linux what a host sends to itself waits in
a queue, of which 64 packets are taken at once (`int weight_p __read_mostly = 64`, net/core/dev.c, v6.12). -/
def InsideFull (more : Records) : Prop := 64 ≤ more.ipLog.countP fun e => SentInside e

/-- The call makes no message of IP owed, and changes nothing that the answer to a packet hangs on: it is about the sockets or it
is a question. It takes no port from a UDP socket, and sends no datagram to the host itself, which would answer one that has no
receiver. -/
def LeavesIp (g : Program) (step : Step) : Prop :=
  match step.call with
  | .poll .. | .pollEgress .. | .pollOne .. | .addresses .. | .routes .. | .routesApplied | .anyIp _ | .group ..
  | .reassemblyTimeout .. | .receiveLimit _ | .hardware .. | .learn4 .. | .udpClose .. => False
  | .udpSend _ _ to_ _ | .udpRoom _ _ to_ _ =>
      g.anyIp = false ∧ valueOf to_.remote.address ∉ (heldBy step.addressing (isV6 to_.remote.address)).map Prod.fst
  | _ => True

open Classical in
/-- The program after a call in which `more` came on record; `r` is the record with it. -/
def Program.after (o : Offsets) (s : Settings) (g : Program) (step : Step) (r more : Records) (tcpNow : Nat) : Program :=
  let polled := match step.call with
    | .poll .. | .pollEgress .. | .pollOne .. => true
    | _ => false
  { g with
    sent := g.sent ++ step.wrote.map (step.now, ·), got := g.got ++ step.read.map (step.now, ·)
    under := g.under ++ step.read.map fun _ => (g.limit, step.addressing, g.sent.length)
    over := fun h => if ∃ d ∈ g.dials, d.handle = h ∧ ResetCame s g step r d then some .reset else g.over h
    shown := fun h => if ∃ d ∈ g.dials, d.handle = h ∧ OctetsCame s g step r d then (step.read.getLast?.getD []).drop 40
      else g.shown h
    answered := fun h => if ∃ d ∈ g.dials, d.handle = h ∧ AnswerCame s g step d then
        some (word (segmentIn false (packetIn s.medium (step.read.headD []))) 14)
      else g.answered h
    moved := match step.call with
      | .hardware _ true => g.sent.length
      | _ => g.moved
    room := if polled then fun _ => [] else g.room
    leaving := if polled then g.leaving.filter fun x => ¬ (Over o s r x.2 ∧ ¬ OwesReset r) else g.leaving
    icmp := fun h => ((g.nm h).bind fun nm => ((reportsOn nm more.tcpEvents).filterMap icmpOf).getLast?).orElse
      fun _ => g.icmp h
    abandoned := fun h => g.abandoned h +
      ((g.nm h).elim 0 fun nm => ((reportsOn nm more.tcpEvents).map abandonedOf).sum)
    udpError := fun h => ((g.port h).bind fun at_ => (errorsOn at_.1 (passedIn more.udpLog)).getLast?).orElse
      fun _ => g.udpError h
    limit := match step.call with
      | .receiveLimit limit => limit
      | _ => g.limit
    anyIp := match step.call with
      | .anyIp on => on
      | _ => g.anyIp
    groups := groupsAfter g.groups step.call
    asked := match step.call with
      | .addresses asked true => asked
      | _ => g.asked
    routes := match step.call with
      | .routes asked true => asked
      | _ => g.routes
    named := match step.call with
      | .learn4 a m => g.named ++ [(a.val, m.val)]
      | _ => g.named
    routesSet := match step.call with
      | .routes _ true => true
      | .addresses _ true | .routesApplied => false
      | _ => if polled then false else g.routesSet
    settledAt := match step.call with
      | .poll .. | .pollEgress .. => if step.refused = [] ∧ ¬ InsideFull more then some step.now else none
      | .wakeAt .. | .wakeIn .. | .reads _ | .other => g.settledAt
      | _ => none
    since := match step.call with
      | .poll .. | .pollEgress .. =>
          if step.read = [] ∧ step.wrote = [] ∧ step.refused = [] ∧ ¬ InsideFull more then some [] else g.since.map (· ++ [step])
      | _ => if LeavesIp g step then g.since else none
    addrs := heldBy step.addressing, now := step.now
    polledAt := match step.call with
      | .poll .. | .pollEgress .. => g.polledAt ++ [(step.now.toNat / 1000, r)]
      | _ => g.polledAt
    tcpNow }

/-! ## The options of a connection -/

open Classical in
/-- The last setting of this kind that `calls` gave `nm`; `start` when they gave none.
A setting refused because the connection is gone counts as given. -/
def settingNow {A : Type} (calls : List UserCall) (nm : TcpName) (kind : TcpSetting → Option A) (start : A) : A :=
  ((calls.filterMap fun
    | .set n s | .refused (.Set n s) .ConnectionDoesNotExist => if n = nm then kind s else none
    | _ => none).getLast?).getD start

/-- A hop limit set: none is the interface's own. -/
def hopLimitOf : TcpSetting → Option (Option U8)
  | .HopLimit limit => some (match limit with
    | .Set v => some v
    | .Default => none)
  | _ => none

/-- A span in whole milliseconds, a part of one as a whole one. A span past the end of the clock is the whole clock:
what the host does after it comes at the last moment. -/
def wholeMs (span : core.time.Duration) : Nat := (min (ClockEnd.micros span) U64.max + 999) / 1000

/-- Whole milliseconds; none is a time that never comes. -/
def millisOf : Option core.time.Duration → Nat
  | some d => wholeMs d
  | none => U64.max

/-- The time limit of a connection as TCP counts it, in whole milliseconds: rounded up, and one more, since a clock of whole
milliseconds has the start of the limit up to one early. So the limit has all passed when TCP's clock says so: "If data is not
successfully delivered to the destination within the timeout period, the TCP endpoint will abort the connection" (RFC 9293
3.9.1.1). None is a time that never comes. -/
def limitOf : Option core.time.Duration → Nat
  | some d => wholeMs d + 1
  | none => U64.max

/-- The connection `nm` runs with the options `o`. A new connection starts with ACKs at
once, Nagle's algorithm on, Reno, and everything else off. -/
structure RunsWith (calls : List UserCall) (nm : TcpName) (o : sockets.tcp.TcpOptions) : Prop where
  ackDelay : settingNow calls nm (fun | .AckDelayMs v => some v.val | _ => none) 0 =
    min 200 (match o.ack_delay with | some d => wholeMs d | none => 0)
  timestamps : settingNow calls nm (fun | .Timestamps b => some b | _ => none) false = o.timestamps
  nagle : settingNow calls nm (fun | .Nagle b => some b | _ => none) true = o.nagle_enabled
  hopLimit : settingNow calls nm hopLimitOf none = o.hop_limit
  tos : settingNow calls nm (fun | .Tos v => some v | _ => none) 0#u8 = o.tos
  cubic : settingNow calls nm (fun | .Cubic b => some b | _ => none) false =
    (match o.congestion_control with | .Cubic => true | .Reno => false)
  userTimeout : settingNow calls nm (fun | .UserTimeoutMs v => some v.val | _ => none) U64.max = limitOf o.timeout
  keepAlive : settingNow calls nm (fun | .KeepAliveMs v => some v.val | _ => none) U64.max = millisOf o.keep_alive

end

end StackAccept
