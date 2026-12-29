import StackProofs.Acceptance.Refused

/-! # A call told its caller the truth

`TellsTcp` and `TellsUdp` say, for one call, what the layers' records must hold for the
answer the program got: a send that answers how much it took put exactly those octets on
record, a receive gives the octets the record gives, an OPEN is the one asked for. They
also say what the program knows after it.

A call that is refused has one of the reasons of `Refused.lean`, and what a call that only reads
gives is said in `Reads.lean`. The head of `WholeStack.lean` lists what no clause says. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostCall)
open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The user did none of the calls that count: at most, TCP refused some. -/
def Refusals (calls : List UserCall) : Prop := ∀ c ∈ calls, ∃ call why, c = .refused call why

/-- The calls are SENDs on `nm` of `octets`, in as many parts as it took. -/
def SendsOf (calls : List UserCall) (nm : TcpName) (octets : List U8) : Prop :=
  ∃ parts : List (List U8), calls = parts.map (.sent nm) ∧ parts.flatten = octets

/-- The calls are RECEIVEs on `nm` that gave `octets`. -/
def ReceivesOf (calls : List UserCall) (nm : TcpName) (octets : List U8) : Prop :=
  ∃ parts : List (List U8), calls = parts.map (.received nm) ∧ parts.flatten = octets

/-- One continues the other: what was shown of a stream and what was taken agree. -/
def Agree (a b : List U8) : Prop := a <+: b ∨ b <+: a

/-- What an OPEN may do beside opening: end the connection the handle had, be refused for
one port and try the next, and give the new connection its options. -/
def AroundOpen (old : Option TcpName) (new : Option TcpName) : UserCall → Prop
  | .refused .. => True
  | .aborted nm => old = some nm
  | .set nm _ => new = some nm
  | _ => False

/-- Exactly one of the calls opened a connection, `nm`, with `call`. -/
def OpensOnce (calls : List UserCall) (old : Option TcpName) (call : TcpHostCall) (nm : TcpName) : Prop :=
  ∃ before after, calls = before ++ .opened call nm :: after ∧
    ∀ c ∈ before ++ after, AroundOpen old (some nm) c

/-- A passive OPEN on exactly the port and address asked for. -/
def ListensAt (at_ : sockets.ListenEndpoint) (call : TcpHostCall) : Prop :=
  at_.port ≠ 0#u16 ∧ ∃ row bound, call = .OpenPassive row at_.port bound ∧
    bound = (match at_.address with
      | none => .Any
      | some (.V4 octets) => .V4 (core.num.U32.from_be_bytes octets)
      | some (.V6 octets) => .V6 (core.num.U128.from_be_bytes octets))

/-- An active OPEN to exactly the remote asked for, from the address and port asked for, where the
caller named them, in the family of the remote. An address it did not name is one the interface
holds (RFC 1122 4.2.3.7). -/
def ConnectsTo (addressing : iface.Addressing) (remote : addresses.Endpoint) (from_ : sockets.ListenEndpoint) (call : TcpHostCall) : Prop :=
  ∃ row address port, call = .OpenActive row address port remote.address remote.port ∧
    (match from_.address with | some a => address = a | none => HoldsNow addressing address) ∧
    isV6 address = isV6 remote.address ∧ port ≠ 0#u16 ∧ (from_.port ≠ 0#u16 → port = from_.port)

/-- `accept` listens on `row` at the listener's address, with its options. -/
def Relisted (calls : List UserCall) (g g' : Program) (r : Records) (row : sockets.TcpHandle)
    (listener : sockets.listener.Listening) : Prop :=
  ∃ call nm, OpensOnce calls (g.nm row) call nm ∧ ListensAt listener.«local» call ∧
    g' = g.opened row nm (some listener.«local») ∧ RunsWith (userCalls r.tcpEvents) nm (g'.options row)

/-- `accept` takes a new row for the listener, or has none: no place or no name is left. -/
def NextRow (calls : List UserCall) (g g' : Program) (s : Settings) (r : Records)
    (listener kept : sockets.listener.Listening) : Prop :=
  (kept.row = none ∧ Refusals calls ∧ g' = g ∧ (NoTcpPlace s g ∨ NamesUsed r)) ∨
  ∃ row, kept.row = some row ∧ row ∉ g.tcps ∧ (∀ h ∈ g.tcps, h.row ≠ row.row) ∧
    Relisted calls { g with
      tcps := row :: g.tcps, tcpRows := row.row :: g.tcpRows
      options := put g.options row listener.options } g' r row listener

/-- The end the user asked for is on record. Only when the connection had ended, or the
user had ended it before, may TCP have refused it. -/
def Ends (o : Offsets) (s : Settings) (r : Records) (calls : List UserCall) (nm : Option TcpName) (ends : TcpName → UserCall) : Prop :=
  match nm with
  | none => Refusals calls
  | some n => calls = [ends n] ∨ (Refusals calls ∧ ConnectionNow o s r n fun _ log =>
      ended (proj (entries log)) = true ∨ userEnded log = true)

/-- Why `accept` was refused: as its LISTEN, or the options the listener gives a connection. -/
inductive AcceptRefused (s : Settings) (r : Records) (g : Program) (listener : sockets.listener.Listening) :
    sockets.listener.AcceptError → Prop where
  | handle (h : sockets.TcpHandle) (has : listener.row = some h) (unknown : h ∉ g.tcps) :
      AcceptRefused s r g listener .InvalidHandle
  | port (zero : listener.«local».port = 0#u16) : AcceptRefused s r g listener .Unaddressable
  | option (zero : listener.options.hop_limit = some 0#u8) : AcceptRefused s r g listener .InvalidOption
  /-- The program made the socket's connection itself. -/
  | state (h : sockets.TcpHandle) (has : listener.row = some h) (no : g.listens h = none) :
      AcceptRefused s r g listener .InvalidState
  /-- As for a LISTEN: "If there is no room to create a new connection, return "error: insufficient resources"" (RFC 9293 3.10.1). -/
  | reset (h : sockets.TcpHandle) (has : listener.row = some h) (full : NoRoomForReset s r g h) :
      AcceptRefused s r g listener .InvalidState
  | names (used : NamesUsed r) : AcceptRefused s r g listener .InvalidState

/-- Why CLOSE closed nothing: the socket is unknown, or it has no connection, or one that is over
("If the user does not have access to this connection, return 'error: connection illegal for this
process'. Otherwise, return 'error: connection does not exist'", RFC 9293 3.10.4, CLOSED). -/
def CloseRefused (o : Offsets) (s : Settings) (r : Records) (g : Program) (h : sockets.TcpHandle) : Closing → Prop
  | .closed => False
  | .unknownHandle => h ∉ g.tcps
  | .noConnection => h ∈ g.tcps ∧ ∀ nm, g.nm h = some nm → Over o s r nm

open Classical in
/-- What a TCP call told its caller. `calls` is what TCP's record says the user did in
it, `r` the records after it; `g` is what the program knew, and `g'` what it knows now. -/
def TellsTcp (o : Offsets) (s : Settings) (r : Records) (step : Step) (calls : List UserCall) (g g' : Program) :
    ProgramCall → Prop
  | .tcpAdd (.Ok h) => calls = [] ∧ h ∉ g.tcps ∧ (∀ k ∈ g.tcps, k.row ≠ h.row) ∧ h.row.val < s.tcpPlaces ∧
      g' = { g.withoutTcp h with tcps := h :: g.tcps, tcpRows := h.row :: g.tcpRows }
  | .tcpAdd (.Err _) => calls = [] ∧ g' = g ∧ NoTcpPlace s g
  | .tcpListen h at_ (.Ok ()) => h ∈ g.tcps ∧ ∃ call nm, OpensOnce calls (g.nm h) call nm ∧ ListensAt at_ call ∧
      g' = g.opened h nm (some at_) ∧ RunsWith (userCalls r.tcpEvents) nm (g'.options h)
  | .tcpListen h at_ (.Err e) => (∀ c ∈ calls, AroundOpen (g.nm h) none c) ∧ ListenRefused o s r g h at_ e ∧ g' = g
  | .tcpConnect h remote from_ (.Ok ()) => h ∈ g.tcps ∧ ∃ call nm source port, OpensOnce calls (g.nm h) call nm ∧
      ConnectsTo step.addressing remote from_ call ∧
      ¬ DirectedBroadcast step.addressing remote.address ∧
      (∃ row, call = .OpenActive row source port remote.address remote.port) ∧
      g' = { g.opened h nm none with
        dials := (g.opened h nm none).dials ++ [⟨⟨source, port, remote⟩, h, nm, step.now, g.sent.length, g.got.length, r.linkLog.length⟩] } ∧
      RunsWith (userCalls r.tcpEvents) nm (g'.options h)
  | .tcpConnect h remote from_ (.Err e) => (∀ c ∈ calls, AroundOpen (g.nm h) none c) ∧ g' = g ∧
      ConnectRefused o s r g step.addressing (msOf step.now) h remote from_ e
  | .tcpAccept listener (.Ok (some h)) kept =>
      listener.row = some h ∧ kept.«local» = listener.«local» ∧ kept.options = listener.options ∧
      NextRow calls g g' s r listener kept ∧
      ((g.listens h).isSome → ∀ nm, g.nm h = some nm →
        ConnectionNow o s r nm fun c log => handshakeDone c.agreed log = true ∨ userEnded log = true)
  | .tcpAccept listener (.Ok none) kept =>
      kept.«local» = listener.«local» ∧ kept.options = listener.options ∧
      match listener.row with
      | none => NextRow calls g g' s r listener kept
      | some h => kept.row = some h ∧
          ((calls = [] ∧ g' = g ∧ ((g.listens h).isSome → ∀ nm, g.nm h = some nm →
              ConnectionNow o s r nm fun c log => handshakeDone c.agreed log = false)) ∨
            Relisted calls g g' r h listener)
  | .tcpAccept listener (.Err e) kept => (∀ c ∈ calls, AroundOpen (listener.row.bind g.nm) none c) ∧ g' = g ∧
      kept = listener ∧ AcceptRefused s r g listener e
  | .tcpClose h .closed => h ∈ g.tcps ∧ g' = g.ending h (some .closing) ∧ g.over h ≠ some .aborted ∧ g.over h ≠ some .reset ∧ ∃ n, g.nm h = some n ∧ (calls = [.closed n] ∨
      (Refusals calls ∧ ConnectionNow o s r n fun _ log => ended (proj (entries log)) = false ∧ userEnded log = true))
  | .tcpClose h no => Refusals calls ∧ g' = g.ending h none ∧ CloseRefused o s r g h no
  | .tcpAbort h (.Ok ()) => h ∈ g.tcps ∧ Ends o s r calls (g.nm h) .aborted ∧ g' = g.ending h (some .aborted)
  | .tcpRelease h (.Ok ()) => h ∈ g.tcps ∧ g' = g.withoutTcp h ∧
      (match g.nm h with
        | none => Refusals calls
        | some n => calls = [.released n] ∨
            ∃ why rest, calls = .refused (.Release n) why :: rest ∧ Ends o s r rest (some n) .aborted)
  | .tcpRemove h (.Ok ()) => h ∈ g.tcps ∧ Ends o s r calls (g.nm h) .aborted ∧ g' = g.withoutTcp h
  | .tcpAbort h (.Err _) | .tcpRelease h (.Err _) | .tcpRemove h (.Err _) => h ∉ g.tcps ∧ calls = [] ∧ g' = g
  | .tcpOptions h asked (.Ok ()) => h ∈ g.tcps ∧
      g' = { g with
        options := put g.options h asked, answered := put g.answered h none
        timeout := put g.timeout h (if ∃ nm, g.nm h = some nm ∧ Over o s r nm then g.timeout h else asked.timeout) } ∧
      asked.hop_limit ≠ some 0#u8 ∧
      (∀ c ∈ calls, (∃ n v, c = .set n v ∧ g.nm h = some n) ∨ ∃ call why, c = .refused call why) ∧
      ∀ nm, g.nm h = some nm → RunsWith (userCalls r.tcpEvents) nm asked
  | .tcpOptions h asked (.Err e) => calls = [] ∧ g' = g ∧
      (match e with | .InvalidHandle => h ∉ g.tcps | .InvalidOption => asked.hop_limit = some 0#u8)
  -- It takes all the octets, or some, as many as fill the buffer.
  | .tcpSend h data (.Ok n) => g.over h = none ∧ n.val ≤ data.length ∧
      g' = { g with room := put g.room h [], gave := put g.gave h (g.gave h ++ data.take n.val) } ∧
      (n.val = data.length ∨ 0 < n.val ∧ BufferFull o s r g h) ∧ ∃ nm, g.nm h = some nm ∧ SendsOf calls nm (data.take n.val)
  | .tcpSend h _ (.Err e) => Refusals calls ∧ g' = { g with room := put g.room h [] } ∧ SendRefused o s r g h none e
  | .tcpRoom h (.Ok written) => calls = [] ∧ g.over h = none ∧ written ≠ [] ∧ (∃ nm, g.nm h = some nm ∧
      ConnectionNow o s r nm fun _ log => takesData log) ∧ g' = { g with room := put g.room h written }
  | .tcpRoom h (.Err e) => calls = [] ∧ g' = { g with room := put g.room h [] } ∧ SendRefused o s r g h none e
  | .tcpWritten h count (.Ok ()) => h ∈ g.tcps ∧ count.val ≤ (g.room h).length ∧
      g' = { g with room := put g.room h [], gave := put g.gave h (g.gave h ++ (g.room h).take count.val) } ∧
      (count.val = 0 ∧ calls = [] ∨ g.over h = none ∧ ∃ nm, g.nm h = some nm ∧ SendsOf calls nm ((g.room h).take count.val))
  | .tcpWritten h count (.Err e) => Refusals calls ∧ g' = { g with room := put g.room h [] } ∧
      SendRefused o s r g h (some count) e
  -- No octets are given only when some wait and none was asked for.
  | .tcpShown h most (.Ok octets) => calls = [] ∧ octets.length ≤ most ∧ ∃ nm, g.nm h = some nm ∧ Agree octets (g.shown h) ∧
      (if octets = [] then most = 0 ∧ ¬ NoneWaits o s r nm else Receivable o s r nm octets) ∧
      g' = { g with shown := put g.shown h (if octets.length ≤ (g.shown h).length then g.shown h else octets) }
  | .tcpTaken h most (.Ok octets) => octets.length ≤ most ∧ ∃ nm, g.nm h = some nm ∧ Agree octets (g.shown h) ∧
      ReceivesOf calls nm octets ∧ (octets = [] → most = 0 ∧ ¬ NoneWaits o s r nm) ∧
      g' = { g with shown := put g.shown h ((g.shown h).drop octets.length) }
  | .tcpConsume h count (.Ok ()) => ∃ nm octets, g.nm h = some nm ∧ octets.length = count.val ∧
      Agree octets (g.shown h) ∧ ReceivesOf calls nm octets ∧
      g' = { g with shown := put g.shown h ((g.shown h).drop count.val) }
  | .tcpShown h _ (.Err e) | .tcpTaken h _ (.Err e) => Refusals calls ∧ g' = g ∧ ReceiveRefused o s r g h none e
  | .tcpConsume h count (.Err e) => Refusals calls ∧ g' = g ∧ ReceiveRefused o s r g h (some count) e
  | .tcpError h (.Ok told) => calls = [] ∧ h ∈ g.tcps ∧ told = g.icmp h ∧ g' = { g with icmp := put g.icmp h none }
  | .tcpAbandoned h (.Ok count) => calls = [] ∧ h ∈ g.tcps ∧ count.val = min (g.abandoned h) U64.max ∧
      g' = { g with abandoned := put g.abandoned h 0 }
  | .tcpError h (.Err _) | .tcpAbandoned h (.Err _) => calls = [] ∧ h ∉ g.tcps ∧ g' = g
  | _ => calls = []

/-- The source a send asks for: the address it names, or the one its socket is bound to; `none` leaves it to the host. The unspecified
address names none. For IPv4 the host then chooses, whatever the socket is bound to (Linux v6.12, `ip_cmsg_send` in
net/ipv4/ip_sockglue.c and `udp_sendmsg` in net/ipv4/udp.c), but by the permission 0.0.0.0 is the source. For IPv6, "if an address is
currently bound to the socket, it is used as the source address" (RFC 3542 6.2). -/
def Program.asksSource (g : Program) (h : sockets.UdpHandle) (to_ : sockets.udp.UdpTo) : Option addresses.Address :=
  match to_.«local» with
  | none => g.bound h
  | some a => if valueOf a ≠ 0 then some a else if isV6 a then g.bound h else if g.permitted h then some a else none

/-- `sent` was queued as the program asked, and it is one that can go: to an address and a port that
name something, no longer than UDP's length can say (RFC 768), and from an address of the host (RFC
1122 4.1.3.6), from one that is left to the interface, or from 0.0.0.0 by the permission, to the
limited broadcast address alone. An IPv6 address under test is no source yet (RFC 4862 5.4). -/
structure QueuedAs (s : Settings) (r : Records) (sent : Datagram) (g : Program) (addressing : iface.Addressing) (h : sockets.UdpHandle) (data : List U8)
    (to_ : sockets.udp.UdpTo) : Prop where
  port : g.port h = some (sent.slot, sent.srcPort)
  dest : sent.to_ = to_
  data : sent.data = data
  /-- The source is the one asked for, of the family of the remote. -/
  source : ∀ a, g.asksSource h to_ = some a → sent.source = a
  family : ∀ a, to_.«local» = some a → isV6 a = isV6 to_.remote.address
  /-- Where the unspecified address leaves it to the host, it is one the host may choose for the remote: "the networking software MUST
  choose a source address" (RFC 1122 3.3.4.2). -/
  chosen : to_.«local» ≠ none → g.asksSource h to_ = none → SourceFor s r addressing to_.remote.address (some sent.source)
  held : g.anyIp = true ∨ Unspecified sent.source ∨ (HoldsNow addressing sent.source ∧ ¬ Tentative s r addressing sent.source)
  remote : ¬ Unspecified to_.remote.address ∧ to_.remote.port ≠ 0#u16 ∧ isV6 sent.source = isV6 to_.remote.address
  long : (if isV6 to_.remote.address then 8 else 28) + sent.data.length ≤ 65535
  permitted : sent.permitted = true → g.permitted h = true ∧ isV6 to_.remote.address = false ∧
    valueOf to_.remote.address = 2 ^ 32 - 1
  hop : sent.hop = (g.udpOptions h).hop_limit
  df : sent.df = (g.udpOptions h).df_mode

/-- What a UDP call told its caller. `sends` are the datagrams accepted in it. -/
def TellsUdp (s : Settings) (r : Records) (addressing : iface.Addressing) (sends : List Datagram)
    (calls : List UdpCall) (g g' : Program) : ProgramCall → Prop
  | .udpAdd (.Ok h) => sends = [] ∧ calls = [] ∧ h ∉ g.udps ∧ (∀ k ∈ g.udps, k.row ≠ h.row) ∧
      h.row.val < s.udpPlaces ∧ g' = { g.withoutUdp h with udps := h :: g.udps, udpRows := h.row :: g.udpRows }
  | .udpAdd (.Err _) => sends = [] ∧ calls = [] ∧ g' = g ∧ NoUdpPlace s r g
  | .udpBind h at_ (.Ok ()) => sends = [] ∧ h ∈ g.udps ∧ g.port h = none ∧ ∃ port slot, slot.val = h.row.val ∧
      calls = [.bound ⟨at_.address, at_.port, none⟩ port slot] ∧ port.port ≠ 0#u16 ∧
      port.address = at_.address ∧ (at_.port ≠ 0#u16 → port.port = at_.port) ∧
      g' = { g with port := put g.port h (some (slot, port.port)), bound := put g.bound h at_.address }
  | .udpBind h at_ (.Err e) => sends = [] ∧ calls = [] ∧ g' = g ∧ BindRefused s r g addressing h at_ e
  | .udpClose h (.Ok ()) => sends = [] ∧ h ∈ g.udps ∧ g' = g.withoutUdp h ∧
      (match g.port h with | none => ∀ c ∈ calls, ∃ slot, c = .closed slot | some (slot, _) => calls = [.closed slot])
  | .udpClose h (.Err _) => sends = [] ∧ calls = [] ∧ h ∉ g.udps ∧ g' = g
  | .udpOptions h asked (.Ok ()) => sends = [] ∧ calls = [] ∧ h ∈ g.udps ∧ asked.hop_limit ≠ some 0#u8 ∧
      g' = { g with udpOptions := put g.udpOptions h asked }
  | .udpOptions h asked (.Err e) => sends = [] ∧ calls = [] ∧ g' = g ∧
      (match e with | .InvalidHandle => h ∉ g.udps | .InvalidOption => asked.hop_limit = some 0#u8)
  | .udpSend h data to_ (.Ok ()) => calls = [] ∧ g' = { g with draft := put g.draft h none } ∧
      ∃ sent, sends = [sent] ∧ QueuedAs s r sent g addressing h data to_
  | .udpSend h data to_ (.Err e) => sends = [] ∧ calls = [] ∧ (g' = g ∨ g' = { g with draft := put g.draft h none }) ∧
      DatagramRefused s r g addressing h data.length to_ e
  | .udpRoom h len to_ (.Ok written) => sends = [] ∧ calls = [] ∧ written.length = len.val ∧ (g.port h).isSome ∧
      g' = { g with draft := put g.draft h (some (written, to_)), drafted := put g.drafted h r.ended.length }
  | .udpRoom h len to_ (.Err e) => sends = [] ∧ calls = [] ∧ (g' = g ∨ g' = { g with draft := put g.draft h none }) ∧
      DatagramRefused s r g addressing h len.val to_ e
  | .udpWritten h (.Ok ()) => calls = [] ∧ g' = { g with draft := put g.draft h none } ∧
      ∃ data to_ sent, g.draft h = some (data, to_) ∧ sends = [sent] ∧ QueuedAs s r sent g addressing h data to_
  | .udpWritten h (.Err e) => sends = [] ∧ calls = [] ∧ g' = { g with draft := put g.draft h none } ∧
      WrittenRefused s r g addressing h e
  | .udpRoomGivenUp h (.Ok ()) => sends = [] ∧ calls = [] ∧ h ∈ g.udps ∧ g' = { g with draft := put g.draft h none }
  | .udpRoomGivenUp h (.Err _) => sends = [] ∧ calls = [] ∧ h ∉ g.udps ∧ g' = g
  | .udpShown h most (.Ok (octets, from_)) => sends = [] ∧ calls = [] ∧ octets.length ≤ most ∧
      (∃ slot port options, g.port h = some (slot, port) ∧ ReceivableDatagram s r slot octets options from_ ∧
        (g.next h).Of octets options from_) ∧
      g' = { g with next := put g.next h { g.next h with datagram := some (octets, from_) } }
  | .udpOptionsShown h (.Ok shown) => sends = [] ∧ calls = [] ∧
      (∃ slot port octets options from_, g.port h = some (slot, port) ∧ ReceivableDatagram s r slot octets options from_ ∧
        (g.next h).Of octets options from_ ∧ shown = optionsFrom from_ options) ∧
      g' = { g with next := put g.next h { g.next h with options := some shown } }
  | .udpTaken h most (.Ok (octets, from_)) => sends = [] ∧ octets.length ≤ most ∧
      (∃ slot port held options, g.port h = some (slot, port) ∧ calls = [.received slot held octets options] ∧
        (g.next h).Of octets options from_ ∧
        held.datagram.data.val = octets.length ∧ held.datagram.addrs.src = from_.remote.address ∧
        held.datagram.src_port.getD 0#u16 = from_.remote.port ∧ some held.datagram.addrs.dst = from_.«local») ∧
      g' = { g with next := put g.next h {} }
  | .udpShown h most (.Err e) | .udpTaken h most (.Err e) => sends = [] ∧ calls = [] ∧ g' = g ∧
      ReadRefused s r g h most e ∧ (e = .WouldBlock → g.next h = {})
  | .udpOptionsShown h (.Err e) => sends = [] ∧ calls = [] ∧ g' = g ∧
      ReadRefused s r g h Usize.max e ∧ (e = .WouldBlock → g.next h = {})
  | .udpError h (.Ok told) => sends = [] ∧ calls = [] ∧ h ∈ g.udps ∧ told = g.udpError h ∧
      g' = { g with udpError := put g.udpError h none }
  | .udpError h (.Err _) => sends = [] ∧ calls = [] ∧ h ∉ g.udps ∧ g' = g
  | .udpPermission h on false => sends = [] ∧ calls = [] ∧ g' = g ∧ (on = false → h ∉ g.udps)
  | .udpPermission h on true => sends = [] ∧ calls = [] ∧ h ∈ g.udps ∧ (on = true → (g.port h).isSome ∧ g.bound h = none) ∧
      g' = { g with
        permitted := put g.permitted h on
        stale := if on then g.stale else
          g.stale ++ ((g.port h).elim [] fun at_ => ((waiting r at_.1).filter (·.2.permitted)).map Prod.fst) }
  | _ => sends = [] ∧ calls = []

/-- A call on no socket: it changes nothing the program knows of its sockets. -/
def onInterface : ProgramCall → Bool
  | .poll .. | .pollEgress .. | .pollOne .. | .wakeAt .. | .wakeIn .. | .addresses ..
  | .routes .. | .routesApplied | .anyIp .. | .group .. | .reassemblyTimeout .. | .receiveLimit .. | .hardware .. | .learn4 .. | .reads _ | .other =>
    true
  | _ => false

/-- What the call told its caller is true of the records `r`, of which `more` came in the call. A
call on a socket of TCP does nothing at UDP, and the other way round. -/
def Tells (o : Offsets) (s : Settings) (r more : Records) (g g' : Program) (step : Step) : Prop :=
  TellsTcp o s r step (userCalls more.tcpEvents) g g' step.call ∧
  TellsUdp s r step.addressing (acceptedIn more.udpLog) (udpCalls (ordinaryIn more.udpLog)) g g' step.call ∧
  (onInterface step.call = true → g' = g)

end StackAccept
