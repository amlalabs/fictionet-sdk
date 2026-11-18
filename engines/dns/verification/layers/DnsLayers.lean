import DnsRoutes
import DnsProgress
import DnsReaderAdmission
import UdpEngineSpec
import TcpEngineSpec

/-!
Interface agreement between the DNS engine spec and its neighbors: the UDP
engine spec and the TCP engine spec below, and the callers above.

The three specs do not share Lean types for addresses and ports. DNS has
`Dns.Endpoint` (address octets as `UInt8`, port as `Fin (2^16)`), UDP has
`UdpSpec.Address` (octets as `Fin 256`) and `UdpSpec.Word`, TCP has
`TcpSpec.Address` (`UInt32`, `Fin (2^128)`) and `UInt16`. The conversions
here are the whole adapter between them. TCP's byte stream and DNS octets
are the same type, `List UInt8`.

Down, every output goes somewhere (`destination`, total on `Output`):
* `reachable_output_routed`: every output a reachable state emits has a
  destination: a UDP send, a TCP call (write, active open, close) or a
  caller's result. No emitted output is left without a taker.
* `udp_takes_send`: UDP has a step for every send, consuming it when it has
  room for a command and holding it off when it has not.
  `udp_send_answer` names UDP's answer.
* `tcp_takes_call`: TCP's host has a step for every call.

Up, every output of the layers below is handled (`fromUdp` and `tcpSignal`
are total on `UdpSpec.Delivery` and `TcpSpec.Effect`):
* `dns_accepts_datagram`: a datagram UDP delivers becomes one input the
  engine accepts while it has room. An ICMP report, a datagram from port
  0 and a datagram for an address the engine does not serve become no
  input (RFC 1035 section 7.3 leaves loss to the retransmission timer).
* The TCP adapter (`Link`, `Link.step`, `admit`, `openLink`) keeps, for
  each connection name, the octets TCP delivered and DNS has not read, the
  writes TCP has not accepted, the open it made and the admission it
  granted. `dns_accepts_tcp`: every input it hands DNS is one the engine
  accepts. A SEND hands TCP the write as an owned range (`ownedRange`);
  TCP accepts it by taking that range, with no answer
  (`tcp_room_accepts`), or refuses it for lack of send-buffer room and
  leaves it with the adapter (`tcp_full_refuses`). `refused_write_kept`,
  `refused_write_retried`: a refused SEND keeps the connection and is
  offered again when TCP has room for it, the same octets once.
  `pipelined_frames_after_backpressure`: two frames in
  one delivery wait through a zero-room poll and reach DNS in order.
  `admit_accepts`, `admit_refuses`, `reserved_established`,
  `reservation_returned`: passive opens. `observations_agree`: the frames
  DNS received are exactly the deframed TCP octets, and the writes TCP
  accepted are exactly the DNS writes, in order.

Above:
* `dns_accepts_call`: every caller input has a step.
* `lookup_outcome`: each lookup call begins, is answered at once with a
  failure, is answered busy, or names a handle already in use.
No Lean spec on this branch calls the DNS engine, so the callers' side of
that boundary has nothing to check against.
-/

namespace DnsLayers

open DnsEngine DnsEngine.Interface
open Dns (Bytes Endpoint Message)

private theorem ifPos {α : Type} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by simp [h]

private theorem ifNeg {α : Type} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} :
    (if c then a else b) = b := by simp [h]

private theorem difPos {α : Type} {c : Prop} [Decidable c] (h : c) {t : c → α} {e : ¬ c → α} :
    dite c t e = t h := by simp [h]

private theorem difNeg {α : Type} {c : Prop} [Decidable c] (h : ¬ c) {t : c → α} {e : ¬ c → α} :
    dite c t e = e h := by simp [h]

/-! ## Octets, addresses and ports -/

/-- A DNS octet as a UDP octet. -/
def octet (b : UInt8) : UdpSpec.Octet := ⟨b.toNat, by have := b.toNat_lt; omega⟩

def octets (bs : Bytes) : List UdpSpec.Octet := bs.map octet

/-- UDP octets as DNS octets. -/
def bytes (os : List UdpSpec.Octet) : Bytes := os.map UdpSpec.toU

theorem toU_octet (b : UInt8) : UdpSpec.toU (octet b) = b := by
  rcases b with ⟨⟨f⟩⟩
  rfl

theorem octet_toU (o : UdpSpec.Octet) : octet (UdpSpec.toU o) = o := by
  rcases o with ⟨v, h⟩
  rfl

theorem bytes_octets (bs : Bytes) : bytes (octets bs) = bs := by
  simp only [bytes, octets, List.map_map]
  conv => rhs; rw [← List.map_id bs]
  exact List.map_congr_left fun b _ => toU_octet b

theorem octets_bytes (os : List UdpSpec.Octet) : octets (bytes os) = os := by
  simp only [bytes, octets, List.map_map]
  conv => rhs; rw [← List.map_id os]
  exact List.map_congr_left fun o _ => octet_toU o

theorem octets_length (bs : Bytes) : (octets bs).length = bs.length := List.length_map _

theorem bytes_length (os : List UdpSpec.Octet) : (bytes os).length = os.length :=
  List.length_map _

/-- DNS address octets as a UDP address: four octets are IPv4, sixteen IPv6. -/
def udpAddress (a : Bytes) : Option UdpSpec.Address :=
  if h : a.length = 4 then some (.v4 (octets a) ((octets_length a).trans h))
  else if h : a.length = 16 then some (.v6 (octets a) ((octets_length a).trans h))
  else none

/-- A UDP address as DNS address octets. -/
def dnsAddress (a : UdpSpec.Address) : Bytes := bytes a.octets

theorem dnsAddress_length (a : UdpSpec.Address) :
    (dnsAddress a).length = 4 ∨ (dnsAddress a).length = 16 := by
  cases a with
  | v4 o four => exact Or.inl ((bytes_length o).trans four)
  | v6 o sixteen => exact Or.inr ((bytes_length o).trans sixteen)

theorem udpAddress_some {a : Bytes} (h : a.length = 4 ∨ a.length = 16) :
    ∃ x, udpAddress a = some x ∧ dnsAddress x = a := by
  unfold udpAddress
  rcases h with h | h
  · exact ⟨_, difPos h, bytes_octets a⟩
  · have h4 : ¬ a.length = 4 := by omega
    exact ⟨_, (difNeg h4).trans (difPos h), bytes_octets a⟩

theorem udpAddress_dnsAddress (a : UdpSpec.Address) : udpAddress (dnsAddress a) = some a := by
  cases a with
  | v4 o four =>
    have h : (dnsAddress (.v4 o four)).length = 4 := (bytes_length o).trans four
    unfold udpAddress
    rw [difPos h]
    simp only [dnsAddress, UdpSpec.Address.octets, octets_bytes]
  | v6 o sixteen =>
    have h : (dnsAddress (.v6 o sixteen)).length = 16 := (bytes_length o).trans sixteen
    have h4 : ¬ (dnsAddress (.v6 o sixteen)).length = 4 := by omega
    unfold udpAddress
    rw [difNeg h4, difPos h]
    simp only [dnsAddress, UdpSpec.Address.octets, octets_bytes]

/-- A DNS port as a UDP port. -/
def word (p : Fin (2^16)) : UdpSpec.Word := ⟨p.val, by have := p.isLt; omega⟩

/-- DNS address octets as a TCP address (big-endian). -/
def tcpAddress (a : Bytes) : Option TcpSpec.Address :=
  if a.length = 4 then some (.v4 (UInt32.ofNat (Dns.beNat a)))
  else if a.length = 16 then
    some (.v6 ⟨Dns.beNat a % 2 ^ 128, Nat.mod_lt _ (Nat.two_pow_pos 128)⟩)
  else none

theorem tcpAddress_some {a : Bytes} (h : a.length = 4 ∨ a.length = 16) :
    ∃ x, tcpAddress a = some x := by
  unfold tcpAddress
  rcases h with h | h
  · exact ⟨_, ifPos h⟩
  · have h4 : ¬ a.length = 4 := by omega
    exact ⟨_, (ifNeg h4).trans (ifPos h)⟩

/-- A DNS endpoint as a TCP socket. -/
def tcpSocket (e : Endpoint) : Option TcpSpec.Socket :=
  (tcpAddress e.addr).map fun a => ⟨a, UInt16.ofNat e.port.val⟩

/-! ## Down: where each DNS output goes -/

/-- The UDP send for a write on a UDP route: from the local endpoint's
binding to the remote endpoint, with the host's octets as payload. -/
def udpSend (l r : Endpoint) (out : Bytes) : Option UdpSpec.Send :=
  match udpAddress l.addr, udpAddress r.addr with
  | some la, some ra =>
    some { binding := ⟨some la, word l.port⟩, destination := ra,
           destinationPort := word r.port, payload := octets out }
  | _, _ => none

theorem udpSend_some {l r : Endpoint} (hl : Endpoint.Valid l) (hr : Endpoint.Valid r)
    (out : Bytes) :
    ∃ c, udpSend l r out = some c ∧ bytes c.payload = out ∧
      c.binding.port = word l.port ∧ c.destinationPort = word r.port ∧
      c.binding.address.map dnsAddress = some l.addr ∧ dnsAddress c.destination = r.addr := by
  obtain ⟨la, hla, hla'⟩ := udpAddress_some hl.1
  obtain ⟨ra, hra, hra'⟩ := udpAddress_some hr.1
  refine ⟨{ binding := ⟨some la, word l.port⟩, destination := ra,
             destinationPort := word r.port, payload := octets out },
    by simp only [udpSend, hla, hra], bytes_octets out, rfl, rfl, ?_, hra'⟩
  simp only [Option.map_some, hla']

/-- A DNS write as the owned range a SEND hands TCP. The adapter holds each
write in its own buffer of exactly the write's size. -/
def ownedRange (b : Bytes) : ByteStream.Service.Range := ⟨b, b.length⟩

/-- TCP's send buffer has room for `b` beside the unsent and the
unacknowledged octets (RFC 9293 section 3.9.1.2, the condition of
`TcpSpec.stepCore`'s `.write`). -/
def SendRoom (t : TcpSpec.Tcb) (b : Bytes) : Prop :=
  t.unsent.length + (t.sndNext - t.sndUna).toNat + b.length ≤ t.sendCapacity

/-- A call on TCP's application interface (RFC 9293 section 3.9.1). -/
inductive TcpCall where
  /-- Active OPEN from a local socket to a remote one. -/
  | connect (binding : TcpSpec.Binding)
  /-- SEND on a named connection. -/
  | write (connection : Nat) (octets : List UInt8)
  /-- CLOSE of a named connection. -/
  | close (connection : Nat)
  /-- Admit the incoming connection TCP holds pending under this name. -/
  | accept (connection : Nat)
  /-- Refuse the incoming connection TCP holds pending under this name. -/
  | reject (connection : Nat)

/-- Where an output goes. -/
inductive Destination where
  | udp (send : UdpSpec.Send)
  | tcp (call : TcpCall)
  | caller (handle : Nat) (result : Result)

/-- The neighbor that takes each output, with the octets `out` the host
writes for a query or response. A DNS connection key is the TCP connection
name. -/
def destination : Output → Bytes → Option Destination
  | .query (.udp l r) _, out => (udpSend l r out).map .udp
  | .respond (.udp l r) _ _ _ _, out => (udpSend l r out).map .udp
  | .query (.tcp key) _, out => some (.tcp (.write key out))
  | .respond (.tcp key) _ _ _ _, out => some (.tcp (.write key out))
  | .connect l r, _ =>
    match tcpAddress l.addr, tcpSocket r with
    | some la, some rs => some (.tcp (.connect ⟨some la, UInt16.ofNat l.port.val, some rs⟩))
    | _, _ => none
  | .close key, _ => some (.tcp (.close key))
  | .result handle result, _ => some (.caller handle result)

/-- Every output with valid endpoints has a destination. -/
theorem destination_some {o : Output} (h : OutputValid o) (out : Bytes) :
    ∃ d, destination o out = some d := by
  cases o with
  | query r m =>
    cases r with
    | udp l r =>
      obtain ⟨c, hc, _⟩ := udpSend_some h.1 h.2 out
      exact ⟨.udp c, by simp only [destination, hc, Option.map_some]⟩
    | tcp key => exact ⟨_, rfl⟩
  | respond r origin m budget held =>
    cases r with
    | udp l r =>
      obtain ⟨c, hc, _⟩ := udpSend_some h.1 h.2 out
      exact ⟨.udp c, by simp only [destination, hc, Option.map_some]⟩
    | tcp key => exact ⟨_, rfl⟩
  | connect l r =>
    obtain ⟨la, hla⟩ := tcpAddress_some h.1.1
    obtain ⟨ra, hra⟩ := tcpAddress_some h.2.1
    exact ⟨.tcp (.connect ⟨some la, UInt16.ofNat l.port.val,
        some ⟨ra, UInt16.ofNat r.port.val⟩⟩),
      by simp only [destination, tcpSocket, hla, hra, Option.map_some]⟩
  | close key => exact ⟨_, rfl⟩
  | result handle result => exact ⟨_, rfl⟩

/-- Every output the engine emits from a reachable state has a neighbor
that takes it: UDP, TCP or the caller. -/
theorem reachable_output_routed {cfg : Config} (hc : cfg.Valid) (hu : UnicastValid cfg)
    {s t : State} (hs : Reachable cfg s) {i : Input} {o : Output}
    (h : Transition cfg s i (some o) t) (out : Bytes) : ∃ d, destination o out = some d :=
  destination_some (reachable_emitted_valid hc hu hs h) out

/-- UDP takes every send: with room for a command it consumes it and
answers; without, it holds the command off and the host offers it again. -/
theorem udp_takes_send (u : UdpSpec.State) (c : UdpSpec.Send) :
    (UdpSpec.userRoom u = true →
      UdpSpec.Transition u (.userStep (some (.send c))) (.stepped true)
        (UdpSpec.send u c (UdpSpec.sendResult u c))) ∧
    (UdpSpec.userRoom u = false →
      UdpSpec.Transition u (.userStep (some (.send c))) (.stepped false) u) :=
  ⟨fun room => .userSend u c _ room rfl, fun busy => .userFull u (.send c) busy⟩

/-- UDP's answer to a send it consumed is the next answer it gives up. -/
theorem udp_send_answer (u : UdpSpec.State) (c : UdpSpec.Send) :
    (UdpSpec.answerOutput (UdpSpec.send u c (UdpSpec.sendResult u c))).1 =
      some (.sent (UdpSpec.sendResult u c)) := rfl

/-- TCP's host takes every call: an active OPEN under a new name, or a
SEND, CLOSE, accept or reject on a named connection. `choice`, `config` and
the accepted connection's `iss` are TCP's own; the premises are the ones
TCP's step relation asks. -/
theorem tcp_takes_call (src : TcpSpec.IssSource) (h : TcpSpec.Host) (fresh : Nat)
    (call : TcpCall) (config : TcpSpec.Tcb) (choice : TcpSpec.Choice) (iss : Int)
    (settings : TcpSpec.ValidConfig config) (allowed : TcpSpec.Allowed config choice)
    (hchoice : TcpSpec.HostChoice h choice)
    (batch : ∀ c ∈ h.connections, c.engine.tcb.batchPending = false)
    (hiss : ∀ c ∈ h.connections,
      (TcpSpec.Event.accept iss).freshIss (src.forPair c.engine.pair) h.now) :
    TcpSpec.HostStep src h
      (match call with
      | .connect binding => h.open fresh binding true config src choice
      | .write key out => h.command key (.write (ownedRange out) false) src choice
      | .close key => h.command key .close src choice
      | .accept key => h.command key (.accept iss) src choice
      | .reject key => h.command key .reject src choice) := by
  cases call with
  | connect binding => exact .open h fresh binding true config choice settings allowed
  | write key out =>
    exact .command h key (.write (ownedRange out) false) choice rfl hchoice
      (fun _ _ _ => True.intro)
      (fun c member => .inl (batch c member))
  | close key =>
    exact .command h key .close choice rfl hchoice (fun _ _ _ => True.intro)
      (fun c member => .inl (batch c member))
  | accept key =>
    exact .command h key (.accept iss) choice rfl hchoice (fun c member _ => hiss c member)
      (fun c member => .inl (batch c member))
  | reject key =>
    exact .command h key .reject choice rfl hchoice (fun _ _ _ => True.intro)
      (fun c member => .inl (batch c member))

/-- TCP accepts a DNS write by taking its owned range: on a connection that
takes SENDs, a nonempty write with send-buffer room is queued exactly, and
TCP answers nothing (RFC 9293 section 3.9.1.2, immediate local
acceptance). -/
theorem tcp_room_accepts (t : TcpSpec.Tcb) (choice : TcpSpec.Choice) (out : Bytes)
    (nonempty : out ≠ []) (writable : TcpSpec.writable t.state)
    (notClosing : t.closeQueued = false) (room : SendRoom t out) :
    TcpSpec.stepCore t choice (.write (ownedRange out) false) =
      ({ t with unsent := t.unsent ++ out }, [], false) := by
  have state : ¬(t.state = .listen ∨ t.state = .pending) := by
    cases h : t.state <;> simp_all [TcpSpec.writable]
  unfold SendRoom at room
  simp [TcpSpec.stepCore, ownedRange, state, writable, notClosing, nonempty, room]

/-- Without send-buffer room TCP refuses the write with `error resources`
and changes nothing: the range stays with the adapter. -/
theorem tcp_full_refuses (t : TcpSpec.Tcb) (choice : TcpSpec.Choice) (out : Bytes)
    (nonempty : out ≠ []) (writable : TcpSpec.writable t.state)
    (notClosing : t.closeQueued = false) (full : ¬ SendRoom t out) :
    TcpSpec.stepCore t choice (.write (ownedRange out) false) =
      (t, [.error .resources], false) := by
  have state : ¬(t.state = .listen ∨ t.state = .pending) := by
    cases h : t.state <;> simp_all [TcpSpec.writable]
  unfold SendRoom at full
  simp [TcpSpec.stepCore, ownedRange, state, writable, notClosing, nonempty, full]

/-! ## Up: what each output of the layers below becomes -/

/-- The input a UDP delivery becomes. A datagram becomes the reader's input
for its payload on the route from its destination to its source. An ICMP
report becomes none: the engine's retransmission timer covers loss
(RFC 1035 section 7.3). A datagram from port 0 has no endpoint to answer
(RFC 768), and one for an address the engine neither listens on nor
queries from is not the engine's. -/
def fromUdp (cfg : Config) (host : Host) : UdpSpec.Delivery → Option Input
  | .icmpError _ => none
  | .datagram r =>
    if h : r.sourcePort < 2 ^ 16 ∧ r.destinationPort < 2 ^ 16 then
      let l : Endpoint := ⟨dnsAddress r.destination, ⟨r.destinationPort, h.2⟩⟩
      let remote : Endpoint := ⟨dnsAddress r.source, ⟨r.sourcePort, h.1⟩⟩
      if 0 < r.sourcePort ∧ 0 < r.destinationPort ∧ r.payload.length ≤ 65535 ∧
          (l ∈ cfg.listeners ∨ ∃ src ∈ cfg.sources, src.addr = l.addr) then
        some (host.deliver (.udp l remote) (bytes r.payload))
      else none
    else none

/-- Every input a UDP delivery becomes is one the layers below can supply
while the engine has room, and the engine has a step for it. Without room
the host leaves the datagram in UDP's receive buffer. -/
theorem dns_accepts_datagram {cfg : Config} (hc : Admitted cfg) {host : Host}
    (hd : ∀ r b, Delivers r b (host.deliver r b)) {s : State} (hs : Reachable cfg s)
    (hroom : ServerRoom cfg s) {d : UdpSpec.Delivery} {i : Input}
    (h : fromUdp cfg host d = some i) :
    InputBelow cfg s i ∧ ∃ o t, Transition cfg s i o t := by
  have hbelow : InputBelow cfg s i := by
    cases d with
    | icmpError e => cases h
    | datagram r =>
      simp only [fromUdp] at h
      split at h
      · rename_i hports
        split at h
        · rename_i hok
          obtain ⟨hsp, hdp, hlen, hserve⟩ := hok
          have hi : host.deliver _ _ = i := Option.some.inj h
          have hdel := hd (.udp ⟨dnsAddress r.destination, ⟨r.destinationPort, hports.2⟩⟩
            ⟨dnsAddress r.source, ⟨r.sourcePort, hports.1⟩⟩) (bytes r.payload)
          rw [hi] at hdel
          have hl : Endpoint.Valid ⟨dnsAddress r.destination, ⟨r.destinationPort, hports.2⟩⟩ :=
            ⟨dnsAddress_length _, hdp⟩
          have hr : Endpoint.Valid ⟨dnsAddress r.source, ⟨r.sourcePort, hports.1⟩⟩ :=
            ⟨dnsAddress_length _, hsp⟩
          have hsize : (bytes r.payload).length ≤ 65535 := by rw [bytes_length]; exact hlen
          cases i with
          | message route m n =>
            obtain ⟨rfl, hdec, rfl⟩ := hdel
            exact ⟨⟨hl, hr, hserve⟩, hroom, _, rfl, hsize, hdec⟩
          | malformed route f =>
            obtain ⟨rfl, herr, hrec⟩ := hdel
            exact ⟨⟨hl, hr, hserve⟩, hroom, _, hsize, herr, hrec⟩
          | _ => exact hdel.elim
        · cases h
      · cases h
  exact ⟨hbelow, reachable_accepts hc hs hbelow⟩

/-! ## Up from TCP: the adapter

TCP answers each call the host makes (RFC 9293 section 3.9.1) and reports
asynchronous effects on each connection name. The adapter keeps, for each
name, what DNS needs across those effects, and it is the only place a TCP
effect becomes a DNS input.
* `unread`: the octets TCP delivered that DNS has not read as frames. TCP
  delivers owned ranges (`data`), so the adapter owns them. A poll reads one complete
  frame, and only while DNS has room (`linkSlots`). Complete pipelined
  frames wait here through a zero-room interval and are read on a later
  poll, also after the peer's end of stream (RFC 7766 section 6.2.1.1).
* `writes`: DNS writes TCP has not accepted, oldest first, each an owned
  range the adapter holds. A SEND transfers the head range to TCP. TCP
  accepts it by taking it, with an empty answer, and refuses a SEND that
  does not fit its send buffer with `error resources`, keeping the
  connection (`TcpSpec.stepCore`, `.write`). TCP sends no notice when room
  returns; the adapter is offered `sendRoom` when TCP's send buffer has
  room for the head write (`SendRoom`), and then offers the same octets
  again. At most one SEND is outstanding, so one range at a time crosses
  to TCP. Only TCP's answer to the write decides the
  write's outcome. Transport termination is TCP's `reset` or `closed`; TCP
  sends one of them with every asynchronous error.
* `client`: the adapter made the open. A failed or ended open becomes
  `connectFailed` for exactly that open's endpoints.
* `reserved`: TCP holds an incoming SYN pending (`request`) until the host
  accepts or rejects it. The adapter accepts only on a listener and with a
  unit of retained credit beyond the units already reserved (`admit`). It
  holds that unit until TCP confirms establishment or the connection ends
  first.
* `eof`: the peer ended its direction. DNS keeps answering the queries that
  came before it (TCP's CLOSE-WAIT still takes writes). The adapter reports
  the close once no complete frame, held question, queued reply or waiting
  write remains (RFC 7766 section 6.2.4).
* `received`, `framed`, `submitted`, `accepted`: what was observed on each
  side, for `observations_agree`. No decision reads them.
-/

/-- What the DNS host keeps for one TCP connection name. -/
structure Link where
  key : Nat
  localEndpoint : Endpoint
  remote : Endpoint
  /-- The adapter opened it for resolver traffic; otherwise a peer opened it
  to a listener. -/
  client : Bool
  /-- TCP confirmed establishment and DNS took the connection. -/
  up : Bool := false
  /-- An accepted incoming open holding one unit of retained credit. -/
  reserved : Bool := false
  /-- The name is finished for DNS. -/
  ended : Bool := false
  unread : Bytes := []
  eof : Bool := false
  writes : List Bytes := []
  /-- TCP refused the head write for lack of room. -/
  blocked : Bool := false
  /-- DNS closed; TCP's CLOSE follows the waiting writes. -/
  closing : Bool := false
  received : Bytes := []
  framed : List Bytes := []
  submitted : List Bytes := []
  accepted : List Bytes := []

/-- What happens on one connection name. -/
inductive LinkEvent where
  /-- TCP's answer to the SEND of the head write: empty when TCP took the
  range, or an error. -/
  | writeAnswer (answer : List TcpSpec.Effect)
  /-- TCP's send buffer has room for the head write (`SendRoom`). -/
  | sendRoom
  /-- TCP's answer to the active OPEN. -/
  | openAnswer (effect : TcpSpec.Effect)
  /-- An effect TCP reports on the name outside a call's answer. -/
  | effect (effect : TcpSpec.Effect)
  /-- DNS wrote octets on the connection (`destination`). -/
  | write (octets : Bytes)
  /-- DNS closed the connection. -/
  | close
  /-- DNS took a step: read the next frame if it has room, or report the
  close after the peer's end of stream. -/
  | poll

/-- Reservation slots left for reading: server room, and retained credit
beyond the `reserved` units accepted incoming opens hold. -/
def linkSlots (cfg : Config) (s : State) (reserved : Nat) : Nat :=
  min (cfg.maxQueued - serverRetained s) (cfg.maxRetained - (retainedCredits s + reserved))

theorem linkSlots_room {cfg : Config} {s : State} {reserved : Nat}
    (h : 0 < linkSlots cfg s reserved) : ServerRoom cfg s := by
  apply (readSlots_positive cfg s).mp
  unfold linkSlots at h
  unfold readSlots
  omega

/-- The connection DNS takes when TCP confirms it. -/
def Link.connection (k : Link) (s : State) : Connection :=
  { key := k.key, localEndpoint := k.localEndpoint, remote := k.remote, client := k.client,
    activity := s.now }

/-- DNS has nothing left on the name: no held question, no queued reply and
no waiting write. -/
def Link.idle (k : Link) (s : State) : Bool :=
  k.writes.isEmpty && !(s.asked.any fun a => a.route == .tcp k.key) &&
    !(s.output.any (·.uses k.key))

/-- What DNS hears when the name ends: a close for a connection it took, a
failed open for the open the adapter made, nothing for an incoming open DNS
never saw. -/
def Link.lost (k : Link) : List Input :=
  if k.up then [.closed k.key]
  else if k.client then [.connectFailed k.localEndpoint k.remote]
  else []

def Link.finish (k : Link) : Link := { k with ended := true, reserved := false }

/-- TCP's answer to the SEND of the head write. An empty answer is TCP
taking the range: the head write is accepted, and the next waiting write
is sent, or the CLOSE that waited for the writes. `error resources` keeps
the write for a retry; any other error ends the name. -/
def Link.answer (k : Link) : List TcpSpec.Effect → Link × List Input × List TcpCall
  | [] =>
    match k.writes with
    | h :: t =>
      if k.ended = false then
        match t with
        | h' :: _ =>
          ({ k with writes := t, blocked := false, accepted := k.accepted ++ [h] }, [],
            [.write k.key h'])
        | [] =>
          if k.closing = true then
            (({ k with writes := t, blocked := false, accepted := k.accepted ++ [h] }).finish,
              [], [.close k.key])
          else ({ k with writes := t, blocked := false, accepted := k.accepted ++ [h] }, [], [])
      else (k, [], [])
    | [] => (k, [], [])
  | [.error .resources] =>
    (if k.ended = false ∧ k.writes ≠ [] then { k with blocked := true } else k, [], [])
  | [.error _] =>
    if k.ended = false then (k.finish, k.lost, []) else (k, [], [])
  | _ => (k, [], [])

open Classical in
/-- One event on one name: the next state of the name, the inputs DNS gets
and the calls TCP gets. `s` is the DNS state, `reserved` the units all
accepted incoming opens hold. -/
noncomputable def Link.step (cfg : Config) (host : Host) (s : State) (reserved : Nat)
    (k : Link) : LinkEvent → Link × List Input × List TcpCall
  | .poll =>
    if k.ended = false ∧ k.up = true then
      match Dns.Interface.readFrame k.unread with
      | some (b, rest) =>
        if 0 < linkSlots cfg s reserved then
          ({ k with unread := rest, framed := k.framed ++ [b] },
            [host.deliver (.tcp k.key) b], [])
        else (k, [], [])
      | none =>
        if k.eof = true ∧ k.idle s = true then (k.finish, [.closed k.key], [])
        else (k, [], [])
    else (k, [], [])
  | .effect .established =>
    if k.ended = false ∧ k.up = false then
      if Establishment cfg s (k.connection s) ∧ CreditRoom cfg s then
        ({ k with up := true, reserved := false }, [.established (k.connection s)], [])
      else (k.finish, k.lost, [.close k.key])
    else (k, [], [])
  | .effect (.data span) =>
    if k.ended = false then
      ({ k with unread := k.unread ++ span.bytes, received := k.received ++ span.bytes }, [], [])
    else (k, [], [])
  | .effect .endOfStream =>
    (if k.ended = false then { k with eof := true } else k, [], [])
  | .effect .reset =>
    if k.ended = false then (k.finish, k.lost, []) else (k, [], [])
  | .effect .closed =>
    if k.ended = false then (k.finish, k.lost, []) else (k, [], [])
  | .effect _ => (k, [], [])
  | .sendRoom =>
    match k.writes with
    | h :: _ =>
      if k.ended = false ∧ k.blocked = true then
        ({ k with blocked := false }, [], [.write k.key h])
      else (k, [], [])
    | [] => (k, [], [])
  | .writeAnswer answer => k.answer answer
  | .openAnswer (.error _) =>
    if k.ended = false ∧ k.up = false then (k.finish, k.lost, []) else (k, [], [])
  | .openAnswer _ => (k, [], [])
  | .write octets =>
    if k.ended = false then
      ({ k with writes := k.writes ++ [octets], submitted := k.submitted ++ [octets] }, [],
        if k.writes = [] then [.write k.key octets] else [])
    else (k, [], [])
  | .close =>
    if k.ended = false then
      if k.writes = [] then (k.finish, [], [.close k.key])
      else ({ k with closing := true }, [], [])
    else (k, [], [])

/-- An incoming connection TCP holds pending under `key`, from `r` to the
local endpoint `l`: accepted on a listener with credit beyond the reserved
units, holding one unit; refused otherwise. -/
def admit (cfg : Config) (s : State) (reserved key : Nat) (l r : Endpoint) :
    Link × List TcpCall :=
  if l ∈ cfg.listeners ∧ retainedCredits s + reserved < cfg.maxRetained then
    ({ key, localEndpoint := l, remote := r, client := false, reserved := true }, [.accept key])
  else ({ key, localEndpoint := l, remote := r, client := false, ended := true }, [.reject key])

/-- DNS's `connect` output under the name `key` the host gives TCP's OPEN. -/
def openLink (key : Nat) (l r : Endpoint) : Link × List Input × List TcpCall :=
  match tcpAddress l.addr, tcpSocket r with
  | some la, some rs =>
    ({ key, localEndpoint := l, remote := r, client := true }, [],
      [.connect ⟨some la, UInt16.ofNat l.port.val, some rs⟩])
  | _, _ =>
    (Link.finish { key, localEndpoint := l, remote := r, client := true },
      [.connectFailed l r], [])

/-- A run of events on one name, with the DNS state and reserved units at
each. -/
noncomputable def Link.run (cfg : Config) (host : Host) :
    Link → List (State × Nat × LinkEvent) → Link × List Input × List TcpCall
  | k, [] => (k, [], [])
  | k, (s, reserved, ev) :: rest =>
    let r := k.step cfg host s reserved ev
    let r' := r.1.run cfg host rest
    (r'.1, r.2.1 ++ r'.2.1, r.2.2 ++ r'.2.2)

/-- The inputs that carry a frame: a message or a malformed message. -/
def isRead : Input → Bool
  | .message _ _ _ | .malformed _ _ => true
  | _ => false

/-! ### Every input the adapter hands DNS is accepted -/

theorem lost_below (cfg : Config) (s : State) (k : Link) {i : Input} (hi : i ∈ k.lost) :
    InputBelow cfg s i := by
  unfold Link.lost at hi
  split at hi
  · rw [List.mem_singleton.mp hi]; trivial
  · split at hi
    · rw [List.mem_singleton.mp hi]; trivial
    · cases hi

theorem step_inputs_below {cfg : Config} {host : Host}
    (hd : ∀ r b, Delivers r b (host.deliver r b)) (s : State) (reserved : Nat) (k : Link)
    (ev : LinkEvent) {i : Input} (hi : i ∈ (k.step cfg host s reserved ev).2.1) :
    InputBelow cfg s i := by
  cases ev with
  | poll =>
    simp only [Link.step] at hi
    split at hi
    · split at hi
      · rename_i b rest hframe
        split at hi
        · rename_i hroom
          rw [List.mem_singleton.mp hi]
          exact delivers_tcp_admitted (linkSlots_room hroom) (readFrame_body_bound hframe)
            (hd _ _)
        · exact absurd hi List.not_mem_nil
      · split at hi
        · rw [List.mem_singleton.mp hi]; trivial
        · exact absurd hi List.not_mem_nil
    · exact absurd hi List.not_mem_nil
  | effect e =>
    cases e <;> simp only [Link.step] at hi <;> repeat' (split at hi)
    all_goals first
      | exact absurd hi List.not_mem_nil
      | exact lost_below cfg s k hi
      | rwa [List.mem_singleton.mp hi]
  | writeAnswer a =>
    simp only [Link.step, Link.answer] at hi
    repeat' (split at hi)
    all_goals first
      | exact absurd hi List.not_mem_nil
      | exact lost_below cfg s k hi
  | sendRoom =>
    simp only [Link.step] at hi
    repeat' (split at hi)
    all_goals exact absurd hi List.not_mem_nil
  | openAnswer e =>
    cases e <;> simp only [Link.step] at hi <;> repeat' (split at hi)
    all_goals first
      | exact absurd hi List.not_mem_nil
      | exact lost_below cfg s k hi
  | write o =>
    simp only [Link.step] at hi
    repeat' (split at hi)
    all_goals exact absurd hi List.not_mem_nil
  | close =>
    simp only [Link.step] at hi
    repeat' (split at hi)
    all_goals exact absurd hi List.not_mem_nil

/-- Split an adapter step into the cases of `Link.step`. -/
syntax "link_cases " ident : tactic
macro_rules
  | `(tactic| link_cases $ev) => `(tactic|
      (cases $ev:ident;
       all_goals (first | (rename_i e; cases (e : TcpSpec.Effect)) | skip);
       all_goals (first | (rename_i r; cases (r : TcpSpec.Error)) | skip);
       all_goals simp only [Link.step, Link.answer];
       all_goals repeat' split))

theorem lost_length (k : Link) : k.lost.length ≤ 1 := by
  unfold Link.lost
  repeat' split
  all_goals simp

/-- One event hands DNS at most one input, checked against the DNS state
the event saw. -/
theorem step_inputs_length (cfg : Config) (host : Host) (s : State) (reserved : Nat)
    (k : Link) (ev : LinkEvent) : (k.step cfg host s reserved ev).2.1.length ≤ 1 := by
  link_cases ev
  all_goals first | exact lost_length k | simp

/-- Every input the adapter hands DNS is one the engine accepts, and the
engine has a step for it. -/
theorem dns_accepts_tcp {cfg : Config} (hc : Admitted cfg) {host : Host}
    (hd : ∀ r b, Delivers r b (host.deliver r b)) {s : State} (hs : Reachable cfg s)
    (reserved : Nat) (k : Link) (ev : LinkEvent) {i : Input}
    (hi : i ∈ (k.step cfg host s reserved ev).2.1) :
    InputBelow cfg s i ∧ ∃ o t, Transition cfg s i o t :=
  have hb := step_inputs_below hd s reserved k ev hi
  ⟨hb, reachable_accepts hc hs hb⟩

theorem openLink_inputs_below (cfg : Config) (s : State) (key : Nat) (l r : Endpoint)
    {i : Input} (hi : i ∈ (openLink key l r).2.1) : InputBelow cfg s i := by
  unfold openLink at hi
  split at hi
  · exact absurd hi List.not_mem_nil
  · rw [List.mem_singleton.mp hi]; trivial

theorem deliver_isRead {host : Host} (hd : ∀ r b, Delivers r b (host.deliver r b))
    (r : Route) (b : Bytes) : isRead (host.deliver r b) = true := by
  have h := hd r b
  generalize host.deliver r b = i at h
  cases i <;> first | rfl | exact h.elim

theorem deliver_ne_connectFailed {host : Host} (hd : ∀ r b, Delivers r b (host.deliver r b))
    (route : Route) (b : Bytes) (l r : Endpoint) : host.deliver route b ≠ .connectFailed l r := by
  intro h
  have := hd route b
  rw [h] at this
  exact this.elim

/-- A failed open is reported only for the open the adapter made on this
name, before TCP confirmed it. -/
theorem step_connectFailed {cfg : Config} {host : Host}
    (hd : ∀ r b, Delivers r b (host.deliver r b)) (s : State) (reserved : Nat) (k : Link)
    (ev : LinkEvent) {l r : Endpoint}
    (hi : Input.connectFailed l r ∈ (k.step cfg host s reserved ev).2.1) :
    k.client = true ∧ k.up = false ∧ l = k.localEndpoint ∧ r = k.remote := by
  have lost : Input.connectFailed l r ∈ k.lost →
      k.client = true ∧ k.up = false ∧ l = k.localEndpoint ∧ r = k.remote := by
    intro h
    unfold Link.lost at h
    split at h
    · simp at h
    · split at h
      · simp only [List.mem_singleton, Input.connectFailed.injEq] at h
        rename_i hup hcl
        exact ⟨by simpa using hcl, by simpa using hup, h.1, h.2⟩
      · exact absurd h List.not_mem_nil
  revert hi
  link_cases ev
  all_goals intro hi
  all_goals first
    | exact absurd hi List.not_mem_nil
    | exact lost hi
    | (simp at hi; done)
    | exact absurd (List.mem_singleton.mp hi).symm (deliver_ne_connectFailed hd _ _ _ _)

/-! ### Writes: a refused SEND is kept and retried -/

/-- TCP's refusal of a SEND for lack of buffer room hands DNS nothing, so
the DNS connection, its held questions and its queued replies are as they
were, and the adapter keeps the connection and every waiting write. -/
theorem refused_write_kept (cfg : Config) (host : Host) (s : State) (reserved : Nat)
    (k : Link) (hk : k.ended = false) (hw : k.writes ≠ []) :
    k.step cfg host s reserved (.writeAnswer [.error .resources]) =
      ({ k with blocked := true }, [], []) := by
  simp [Link.step, Link.answer, hk, hw]

/-- The refused write is offered again, the same octets, when TCP has room
for it, and it is accepted once: TCP taking the range (an empty answer)
moves exactly those octets from the waiting writes to the accepted ones. -/
theorem refused_write_retried (cfg : Config) (host : Host) (k : Link) (hk : k.ended = false)
    (hc : k.closing = false) (out : Bytes) (hw : k.writes = [out])
    (s₀ s₁ s₂ : State) (r₀ r₁ r₂ : Nat) :
    k.run cfg host [(s₀, r₀, .writeAnswer [.error .resources]),
        (s₁, r₁, .sendRoom), (s₂, r₂, .writeAnswer [])] =
      ({ k with writes := [], blocked := false, accepted := k.accepted ++ [out] }, [],
        [.write k.key out]) := by
  simp [Link.run, Link.step, Link.answer, hk, hw, hc]

/-- The same run against TCP itself: the adapter's SEND of `out` is refused
by a TCP without send-buffer room and changes nothing there; once TCP has
room, the repeated SEND queues exactly `out` in TCP, and TCP's answers,
fed back to the adapter, move `out` to the accepted writes, once. -/
theorem refused_write_retried_tcp (cfg : Config) (host : Host) (k : Link)
    (hk : k.ended = false) (hc : k.closing = false) (out : Bytes) (hw : k.writes = [out])
    (nonempty : out ≠ []) (t₀ t₁ : TcpSpec.Tcb) (c₀ c₁ : TcpSpec.Choice)
    (w₀ : TcpSpec.writable t₀.state) (n₀ : t₀.closeQueued = false) (full : ¬ SendRoom t₀ out)
    (w₁ : TcpSpec.writable t₁.state) (n₁ : t₁.closeQueued = false) (room : SendRoom t₁ out)
    (s₀ s₁ s₂ : State) (r₀ r₁ r₂ : Nat) :
    (TcpSpec.stepCore t₀ c₀ (.write (ownedRange out) false)).1 = t₀ ∧
    (TcpSpec.stepCore t₁ c₁ (.write (ownedRange out) false)).1.unsent = t₁.unsent ++ out ∧
    k.run cfg host [(s₀, r₀, .writeAnswer (TcpSpec.stepCore t₀ c₀ (.write (ownedRange out) false)).2.1),
        (s₁, r₁, .sendRoom),
        (s₂, r₂, .writeAnswer (TcpSpec.stepCore t₁ c₁ (.write (ownedRange out) false)).2.1)] =
      ({ k with writes := [], blocked := false, accepted := k.accepted ++ [out] }, [],
        [.write k.key out]) := by
  rw [tcp_full_refuses t₀ c₀ out nonempty w₀ n₀ full, tcp_room_accepts t₁ c₁ out nonempty w₁ n₁ room]
  exact ⟨rfl, rfl, refused_write_retried cfg host k hk hc out hw s₀ s₁ s₂ r₀ r₁ r₂⟩

/-- Every write the adapter has seen is accepted by TCP or still waiting,
in the order DNS wrote it. -/
def Link.WritesAgree (k : Link) : Prop := k.accepted ++ k.writes = k.submitted

theorem step_writesAgree (cfg : Config) (host : Host) (s : State) (reserved : Nat) (k : Link)
    (ev : LinkEvent) (h : k.WritesAgree) : (k.step cfg host s reserved ev).1.WritesAgree := by
  cases k
  unfold Link.WritesAgree at *
  dsimp only at h
  subst h
  link_cases ev
  all_goals simp_all [Link.finish]

/-- A SEND the adapter issues carries the write now at the head of the
waiting writes, so the octets TCP sees are ones DNS wrote. -/
theorem step_write_call (cfg : Config) (host : Host) (s : State) (reserved : Nat) (k : Link)
    (ev : LinkEvent) {j : Nat} {x : Bytes}
    (hx : TcpCall.write j x ∈ (k.step cfg host s reserved ev).2.2) :
    j = k.key ∧ (k.step cfg host s reserved ev).1.writes.head? = some x := by
  revert hx
  link_cases ev
  all_goals intro hx
  all_goals first
    | exact absurd hx List.not_mem_nil
    | (simp at hx; done)
    | (simp only [List.mem_singleton, TcpCall.write.injEq] at hx
       obtain ⟨rfl, rfl⟩ := hx
       simp_all)

theorem step_submitted (cfg : Config) (host : Host) (s : State) (reserved : Nat) (k : Link)
    (ev : LinkEvent) : ∃ ys, (k.step cfg host s reserved ev).1.submitted = k.submitted ++ ys := by
  link_cases ev
  all_goals first
    | exact ⟨_, rfl⟩
    | (refine ⟨[], ?_⟩; simp [Link.finish])

/-! ### Reads: frames reach DNS in order, none lost or invented -/

/-- The frame at the front of `u` is a frame however the stream continues
after the octets it was read from (RFC 1035 section 4.2.2). -/
theorem readFrame_prefix {u b rest : Bytes} (h : Dns.Interface.readFrame u = some (b, rest)) :
    ∃ head, u = head ++ rest ∧
      ∀ suf, Dns.deframe (head ++ suf) = (b :: (Dns.deframe suf).1, (Dns.deframe suf).2) := by
  unfold Dns.Interface.readFrame at h
  split at h
  · rename_i hc
    cases h
    refine ⟨u.take (2 + Dns.be16 u 0), (List.take_append_drop _ _).symm, fun suf => ?_⟩
    have hlen : (u.take (2 + Dns.be16 u 0)).length = 2 + Dns.be16 u 0 := by
      simp only [List.length_take]; exact Nat.min_eq_left hc.2
    have key : ∀ m, 2 ≤ m → m ≤ u.length → Dns.be16 (u.take m ++ suf) 0 = Dns.be16 u 0 := by
      intro m hm hmu
      simp only [Dns.be16, Dns.slice, List.drop_zero]
      rw [List.take_append_of_le_length (by simp only [List.length_take]; omega), List.take_take,
        Nat.min_eq_left hm]
    have hbe : Dns.be16 (u.take (2 + Dns.be16 u 0) ++ suf) 0 = Dns.be16 u 0 :=
      key _ (by omega) hc.2
    rw [Dns.deframe]
    have hcond : 2 ≤ (u.take (2 + Dns.be16 u 0) ++ suf).length ∧
        2 + Dns.be16 (u.take (2 + Dns.be16 u 0) ++ suf) 0 ≤
          (u.take (2 + Dns.be16 u 0) ++ suf).length := by
      rw [hbe, List.length_append, hlen]; omega
    simp only [hcond, and_self, ↓reduceDIte]
    rw [hbe]
    have hdrop : (u.take (2 + Dns.be16 u 0) ++ suf).drop (2 + Dns.be16 u 0) = suf := by
      rw [List.drop_append_of_le_length (by omega)]
      simp [hlen]
    have hslice : Dns.slice (u.take (2 + Dns.be16 u 0) ++ suf) 2 (Dns.be16 u 0) =
        Dns.slice u 2 (Dns.be16 u 0) := by
      simp only [Dns.slice]
      rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp only [List.length_drop]; omega),
        List.drop_take]
      simp
    rw [hdrop, hslice]
  · cases h

/-- A frame written whole is read whole. -/
theorem readFrame_tcpFrame {b : Bytes} (h : b.length < 2 ^ 16) (rest : Bytes) :
    Dns.Interface.readFrame (Dns.tcpFrame b ++ rest) = some (b, rest) := by
  have hlen : (Dns.beBytes 2 b.length).length = 2 := by simp [Dns.beBytes]
  have hbe : Dns.be16 (Dns.tcpFrame b ++ rest) 0 = b.length := by
    simpa [Dns.tcpFrame, List.append_assoc] using Dns.Interface.be16_beBytes_two h (b ++ rest)
  unfold Dns.Interface.readFrame
  have hcond : 2 ≤ (Dns.tcpFrame b ++ rest).length ∧
      2 + Dns.be16 (Dns.tcpFrame b ++ rest) 0 ≤ (Dns.tcpFrame b ++ rest).length := by
    rw [hbe]; simp [Dns.tcpFrame, hlen]
  simp only [hcond, and_self, ↓reduceIte]
  rw [hbe]
  have hdrop : (Dns.tcpFrame b ++ rest).drop (2 + b.length) = rest := by
    simp [Dns.tcpFrame, List.append_assoc, List.drop_append, hlen]
  have hslice : Dns.slice (Dns.tcpFrame b ++ rest) 2 b.length = b := by
    simp [Dns.slice, Dns.tcpFrame, List.append_assoc, hlen]
  rw [hdrop, hslice]

theorem lost_isRead (k : Link) : k.lost.filter isRead = [] := by
  unfold Link.lost
  repeat' split
  all_goals rfl

/-- What one event does to the read side: nothing; or TCP delivered octets
`o`; or one complete frame `b` at the front of the unread octets went to
DNS, which had room. -/
theorem step_reads (cfg : Config) (host : Host) (s : State) (reserved : Nat) (k : Link)
    (ev : LinkEvent) :
    let r := k.step cfg host s reserved ev
    r.1.key = k.key ∧
    ((r.1.received = k.received ∧ r.1.unread = k.unread ∧ r.1.framed = k.framed ∧
        r.2.1.filter isRead = []) ∨
      (∃ o, r.1.received = k.received ++ o ∧ r.1.unread = k.unread ++ o ∧
        r.1.framed = k.framed ∧ r.2.1 = []) ∨
      (∃ b rest, Dns.Interface.readFrame k.unread = some (b, rest) ∧
        0 < linkSlots cfg s reserved ∧ r.1.received = k.received ∧ r.1.unread = rest ∧
        r.1.framed = k.framed ++ [b] ∧ r.2.1 = [host.deliver (.tcp k.key) b])) := by
  intro r
  subst r
  link_cases ev
  all_goals first
    | (refine ⟨?_, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩ <;> first | trivial | exact lost_isRead k)
    | (refine ⟨?_, Or.inr (Or.inl ⟨_, rfl, rfl, ?_, ?_⟩)⟩ <;> trivial)
    | (refine ⟨?_, Or.inr (Or.inr ⟨_, _, ‹_›, ‹_›, ?_, ?_, ?_, ?_⟩)⟩ <;> trivial)

/-- The frames handed to DNS, then the frames still unread, are exactly the
frames of the TCP octets received, and the incomplete rest is the same. -/
def Link.ReadAgrees (k : Link) : Prop :=
  ∃ pre, k.received = pre ++ k.unread ∧
    ∀ suf, Dns.deframe (pre ++ suf) = (k.framed ++ (Dns.deframe suf).1, (Dns.deframe suf).2)

theorem Link.ReadAgrees.deframe {k : Link} (h : k.ReadAgrees) :
    Dns.deframe k.received = (k.framed ++ (Dns.deframe k.unread).1, (Dns.deframe k.unread).2) := by
  obtain ⟨pre, hrec, hdef⟩ := h
  rw [hrec, hdef]

theorem step_readAgrees (cfg : Config) (host : Host) (s : State) (reserved : Nat) (k : Link)
    (ev : LinkEvent) (h : k.ReadAgrees) : (k.step cfg host s reserved ev).1.ReadAgrees := by
  obtain ⟨pre, hrec, hdef⟩ := h
  rcases (step_reads cfg host s reserved k ev).2 with
    ⟨h1, h2, h3, _⟩ | ⟨o, h1, h2, h3, _⟩ | ⟨b, rest, hf, _, h1, h2, h3, _⟩
  · exact ⟨pre, by rw [h1, h2]; exact hrec, by rw [h3]; exact hdef⟩
  · exact ⟨pre, by rw [h1, h2, hrec, List.append_assoc], by rw [h3]; exact hdef⟩
  · obtain ⟨head, hu, hhead⟩ := readFrame_prefix hf
    refine ⟨pre ++ head, by rw [h1, h2, hrec, hu, List.append_assoc], fun suf => ?_⟩
    rw [h3, List.append_assoc, hdef, hhead]
    simp

/-- Over any run of events on one name: the read side keeps agreeing with
TCP's octets, and the frame inputs DNS got are the frames added, in order. -/
theorem run_reads {host : Host} (hd : ∀ r b, Delivers r b (host.deliver r b)) (cfg : Config) :
    ∀ (evs : List (State × Nat × LinkEvent)) (k : Link), k.ReadAgrees →
      (k.run cfg host evs).1.ReadAgrees ∧ (k.run cfg host evs).1.key = k.key ∧
      ∃ bs, (k.run cfg host evs).1.framed = k.framed ++ bs ∧
        (k.run cfg host evs).2.1.filter isRead = bs.map (host.deliver (.tcp k.key))
  | [], k, h => ⟨h, rfl, [], by simp [Link.run]⟩
  | (s, reserved, ev) :: rest, k, h => by
    have hstep := step_reads cfg host s reserved k ev
    obtain ⟨ih1, ih2, bs, ih3, ih4⟩ :=
      run_reads hd cfg rest (k.step cfg host s reserved ev).1
        (step_readAgrees cfg host s reserved k ev h)
    simp only [Link.run]
    refine ⟨ih1, ih2.trans hstep.1, ?_⟩
    rw [hstep.1] at ih4
    rcases hstep.2 with ⟨_, _, h3, h4⟩ | ⟨o, _, _, h3, h4⟩ | ⟨b, _, _, _, _, _, h3, h4⟩
    · exact ⟨bs, by rw [ih3, h3], by rw [List.filter_append, h4, ih4]; rfl⟩
    · exact ⟨bs, by rw [ih3, h3], by rw [List.filter_append, h4, ih4]; rfl⟩
    · refine ⟨b :: bs, by rw [ih3, h3]; simp, ?_⟩
      rw [List.filter_append, h4, ih4]
      simp [deliver_isRead hd]

theorem run_writes (cfg : Config) (host : Host) :
    ∀ (evs : List (State × Nat × LinkEvent)) (k : Link), k.WritesAgree →
      (k.run cfg host evs).1.WritesAgree ∧
      (∃ ys, (k.run cfg host evs).1.submitted = k.submitted ++ ys) ∧
      ∀ j x, TcpCall.write j x ∈ (k.run cfg host evs).2.2 →
        j = k.key ∧ x ∈ (k.run cfg host evs).1.submitted
  | [], k, h => ⟨h, ⟨[], by simp [Link.run]⟩, fun _ _ hx => by simp [Link.run] at hx⟩
  | (s, reserved, ev) :: rest, k, h => by
    have hw := step_writesAgree cfg host s reserved k ev h
    obtain ⟨ys, hys⟩ := step_submitted cfg host s reserved k ev
    have hkey := (step_reads cfg host s reserved k ev).1
    obtain ⟨ih1, ⟨zs, ih2⟩, ih3⟩ := run_writes cfg host rest (k.step cfg host s reserved ev).1 hw
    simp only [Link.run]
    refine ⟨ih1, ⟨ys ++ zs, by rw [ih2, hys, List.append_assoc]⟩, fun j x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨hj, hhead⟩ := step_write_call cfg host s reserved k ev hx
      refine ⟨hj, ?_⟩
      rw [ih2]
      apply List.mem_append_left
      rw [← hw]
      apply List.mem_append_right
      exact List.mem_of_mem_head? hhead
    · obtain ⟨hj, hmem⟩ := ih3 j x hx
      exact ⟨hj.trans hkey, hmem⟩

/-- The DNS observations agree with the TCP events and octets they came
from, over any run on a fresh name:
* the frames DNS received, then the frames still unread, are the frames of
  the octets TCP delivered, and what is left over is the same
  (RFC 1035 section 4.2.2, `Dns.deframe`);
* the frame inputs DNS got are those frames, one input per frame, in order;
* the writes TCP accepted, then the writes still waiting, are the writes
  DNS made, each once and in order;
* every SEND carries octets DNS wrote on this name. -/
theorem observations_agree {host : Host} (hd : ∀ r b, Delivers r b (host.deliver r b))
    (cfg : Config) (key : Nat) (l r : Endpoint) (client : Bool)
    (evs : List (State × Nat × LinkEvent)) :
    let k : Link := { key, localEndpoint := l, remote := r, client }
    let run := k.run cfg host evs
    Dns.deframe run.1.received =
        (run.1.framed ++ (Dns.deframe run.1.unread).1, (Dns.deframe run.1.unread).2) ∧
      run.2.1.filter isRead = run.1.framed.map (host.deliver (.tcp key)) ∧
      run.1.accepted ++ run.1.writes = run.1.submitted ∧
      ∀ j x, TcpCall.write j x ∈ run.2.2 → j = key ∧ x ∈ run.1.submitted := by
  intro k run
  have hread : k.ReadAgrees := ⟨[], rfl, fun suf => by simp [k]⟩
  obtain ⟨h1, _, bs, h3, h4⟩ := run_reads hd cfg evs k hread
  obtain ⟨w1, _, w3⟩ := run_writes cfg host evs k rfl
  refine ⟨h1.deframe, ?_, w1, w3⟩
  rw [h4, h3]
  rfl

/-- Two frames in one TCP delivery, followed by the peer's end of stream:
a poll while DNS has no room reads nothing and keeps both; the next two
polls with room hand DNS the two frames in order. -/
theorem pipelined_frames_after_backpressure (cfg : Config) (host : Host) (k : Link)
    (hk : k.ended = false) (hup : k.up = true) (hu : k.unread = []) (b₁ b₂ : Bytes)
    (h₁ : b₁.length < 2 ^ 16) (h₂ : b₂.length < 2 ^ 16) (s₀ s₁ s₂ : State) (r₀ r₁ r₂ : Nat)
    (full : linkSlots cfg s₀ r₀ = 0) (room₁ : 0 < linkSlots cfg s₁ r₁)
    (room₂ : 0 < linkSlots cfg s₂ r₂) :
    let run := k.run cfg host
      [(s₀, r₀, .effect (.data (ownedRange (Dns.tcpFrame b₁ ++ Dns.tcpFrame b₂)))),
       (s₀, r₀, .effect .endOfStream), (s₀, r₀, .poll), (s₁, r₁, .poll), (s₂, r₂, .poll)]
    run.2.1 = [host.deliver (.tcp k.key) b₁, host.deliver (.tcp k.key) b₂] ∧ run.2.2 = [] ∧
      run.1.unread = [] ∧ run.1.framed = k.framed ++ [b₁, b₂] ∧ run.1.ended = false := by
  intro run
  have f₁ := readFrame_tcpFrame h₁ (Dns.tcpFrame b₂)
  have f₂ := readFrame_tcpFrame h₂ []
  rw [List.append_nil] at f₂
  simp [run, Link.run, Link.step, ownedRange, hk, hup, hu, f₁, f₂, full, room₁, room₂]

/-! ### Passive opens: admission and its reservation -/

/-- An incoming connection on a listener, with a unit of credit beyond the
reserved ones, is accepted and holds a reservation. -/
theorem admit_accepts {cfg : Config} {s : State} {reserved key : Nat} {l r : Endpoint}
    (hl : l ∈ cfg.listeners) (hroom : retainedCredits s + reserved < cfg.maxRetained) :
    admit cfg s reserved key l r =
      ({ key, localEndpoint := l, remote := r, client := false, reserved := true },
        [.accept key]) := by
  simp [admit, hl, hroom]

/-- Without a listener or without that credit it is refused, and holds no
reservation. -/
theorem admit_refuses {cfg : Config} {s : State} {reserved key : Nat} {l r : Endpoint}
    (h : l ∉ cfg.listeners ∨ cfg.maxRetained ≤ retainedCredits s + reserved) :
    (admit cfg s reserved key l r).2 = [.reject key] ∧
      (admit cfg s reserved key l r).1.reserved = false ∧
      (admit cfg s reserved key l r).1.ended = true := by
  have hn : ¬ (l ∈ cfg.listeners ∧ retainedCredits s + reserved < cfg.maxRetained) := by
    rintro ⟨hl, hr⟩
    rcases h with h | h
    · exact h hl
    · omega
  simp [admit, hn]

/-- A held reservation carries the accepted connection through
establishment: with its unit still counted (`1 ≤ reserved` and the
reserved units fit the credit), TCP's confirmation becomes DNS's
`established` and the reservation turns into the connection. -/
theorem reserved_established (cfg : Config) (host : Host) (s : State) (reserved : Nat)
    (k : Link) (hk : k.ended = false) (hup : k.up = false)
    (hest : Establishment cfg s (k.connection s))
    (hcredit : retainedCredits s + reserved ≤ cfg.maxRetained) (hheld : 1 ≤ reserved) :
    k.step cfg host s reserved (.effect .established) =
      ({ k with up := true, reserved := false }, [.established (k.connection s)], []) := by
  have hroom : CreditRoom cfg s := by unfold CreditRoom; omega
  simp [Link.step, hk, hup, hest, hroom]

/-- An accepted incoming connection that ends before TCP confirms it
returns its reservation and is never shown to DNS. -/
theorem reservation_returned (cfg : Config) (host : Host) (s : State) (reserved : Nat)
    (k : Link) (hk : k.ended = false) (hup : k.up = false) (hc : k.client = false)
    (e : TcpSpec.Effect) (he : e = .reset ∨ e = .closed) :
    (k.step cfg host s reserved (.effect e)).1.reserved = false ∧
      (k.step cfg host s reserved (.effect e)).1.ended = true ∧
      (k.step cfg host s reserved (.effect e)).2.1 = [] := by
  rcases he with rfl | rfl <;> simp [Link.step, Link.finish, Link.lost, hk, hup, hc]

#print axioms step_inputs_below
#print axioms step_inputs_length
#print axioms dns_accepts_tcp
#print axioms step_connectFailed
#print axioms refused_write_kept
#print axioms refused_write_retried
#print axioms refused_write_retried_tcp
#print axioms tcp_room_accepts
#print axioms tcp_full_refuses
#print axioms observations_agree
#print axioms pipelined_frames_after_backpressure
#print axioms admit_accepts
#print axioms admit_refuses
#print axioms reserved_established
#print axioms reservation_returned

/-! ## Above: callers -/

/-- The inputs a caller makes: a lookup, a server answer turn, the idle
policy, an administrative abort, and zone data the host provisioned. -/
def CallerInput : Input → Prop
  | .lookup _ | .answer _ | .serverIdlePolicy _ | .abortConnection _ => True
  | .replaceZones zones => Provisioned zones
  | _ => False

/-- The engine has a step for every caller input, in every reachable state. -/
theorem dns_accepts_call {cfg : Config} (hc : Admitted cfg) {s : State}
    (hs : Reachable cfg s) {i : Input} (h : CallerInput i) : ∃ o t, Transition cfg s i o t := by
  apply reachable_accepts hc hs
  cases i with
  | lookup _ => exact True.intro
  | answer _ => exact True.intro
  | serverIdlePolicy _ => exact True.intro
  | abortConnection _ => exact True.intro
  | replaceZones zones => exact h
  | _ => exact h.elim

/-- Every lookup call has one of four outcomes: it begins; a failure result
is queued for its handle; it is answered busy at once; or its handle is
already in use and nothing changes. -/
theorem lookup_outcome {cfg : Config} {s t : State} {l : Lookup} {o : Option Output}
    (h : Transition cfg s (.lookup l) o t) :
    (o = none ∧ t = beginLookup cfg s l) ∨
    (o = none ∧ ∃ why, t = enqueue s (.result l.handle (.failed why))) ∨
    (o = some (.result l.handle (.failed .busy)) ∧ t = s) ∨
    (o = none ∧ t = s ∧ ∃ p ∈ s.lookups, p.request.handle = l.handle) := by
  cases h with
  | lookup => exact Or.inl ⟨rfl, rfl⟩
  | expiredLookup => exact Or.inr (Or.inl ⟨rfl, _, rfl⟩)
  | badLookup => exact Or.inr (Or.inl ⟨rfl, _, rfl⟩)
  | duplicateHandle _ hd => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hd⟩))
  | busyLookup => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-! ## Adapter preservation

These statements concern the output and state of the engine actually stepped
by the adapter. Existence of a permitted but unchosen transition would not
establish preservation. The implementation contract is explicit: these are
composition theorems, not a claim that a Rust engine has met that contract.
DNS defines no additional behavioral Extension hook.
-/

/-- A UDP adapter followed by a conforming engine stays in the DNS step
relation and reaches another admitted, reachable state. -/
theorem udp_adapter_preserves {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hs : impl.Reachable cfg st) (room : ServerRoom cfg (impl.view st))
    {d : UdpSpec.Delivery} {i : Input} (hi : fromUdp cfg host d = some i) :
    Transition cfg (impl.view st) i (impl.step st i).1 (impl.view (impl.step st i).2) ∧
      impl.Reachable cfg (impl.step st i).2 := by
  have hb := (dns_accepts_datagram hc h.deliver (h.reachable hc hs) room hi).1
  exact ⟨h.refines cfg hc st i hs hb, .step st i hs hb⟩

/-- Every input the TCP adapter hands DNS, from TCP's effects and answers or
from its own frame reader, keeps the actual engine result in the step
relation. The adapter checks each input against the DNS state it is handed
to, one input per event (`step_inputs_length`). -/
theorem tcp_adapter_preserves {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hs : impl.Reachable cfg st) (reserved : Nat) (k : Link) (ev : LinkEvent)
    {i : Input} (hi : i ∈ (k.step cfg host (impl.view st) reserved ev).2.1) :
    Transition cfg (impl.view st) i (impl.step st i).1 (impl.view (impl.step st i).2) ∧
      impl.Reachable cfg (impl.step st i).2 := by
  have hb := step_inputs_below h.deliver (impl.view st) reserved k ev hi
  exact ⟨h.refines cfg hc st i hs hb, .step st i hs hb⟩

/-- Administrative and application inputs use the same engine relation;
in particular provisioning cannot install arbitrary peer-supplied zones. -/
theorem caller_adapter_preserves {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hs : impl.Reachable cfg st) {i : Input} (hi : CallerInput i) :
    Transition cfg (impl.view st) i (impl.step st i).1 (impl.view (impl.step st i).2) ∧
      impl.Reachable cfg (impl.step st i).2 := by
  have hb : InputBelow cfg (impl.view st) i := by
    cases i <;> first | exact hi | trivial
  exact ⟨h.refines cfg hc st i hs hb, .step st i hs hb⟩

/-- The writer adapter preserves the engine's selected route and wire
contract, and the destination adapter routes precisely those bytes. -/
theorem writer_adapter_preserves {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) (hu : UnicastValid cfg)
    {st : σ} (hs : impl.Reachable cfg st) {i : Input} (hb : InputBelow cfg (impl.view st) i)
    {o : Output} (ho : (impl.step st i).1 = some o) {r : Route} {out : Bytes}
    (hw : host.write o = some (r, out)) :
    o.wire? = some r ∧ Writes o out ∧ ∃ d, destination o out = some d := by
  have step := h.refines cfg hc st i hs hb
  rw [ho] at step
  exact ⟨(h.writeSound o (r, out) hw).1, (h.writeSound o (r, out) hw).2,
    reachable_output_routed hc.1 hu (h.reachable hc hs) step out⟩

#print axioms udp_adapter_preserves
#print axioms tcp_adapter_preserves
#print axioms caller_adapter_preserves
#print axioms writer_adapter_preserves

#print axioms reachable_output_routed
#print axioms udp_takes_send
#print axioms tcp_takes_call
#print axioms dns_accepts_datagram
#print axioms dns_accepts_tcp
#print axioms dns_accepts_call
#print axioms lookup_outcome

end DnsLayers
