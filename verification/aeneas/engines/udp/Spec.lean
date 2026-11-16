namespace UdpSpec

/-! # UDP: RFC 768, RFC 8200 section 8.1, RFC 1122 section 4.1

What a correct UDP engine must do, stated from the RFC text. The engine sits
between one IP layer (below) and the applications on one host (above).

## What the IP layer supplies (environment)

The engine relies on the IP layer for these. Each is a job the cited RFC gives
to IP, or lets either IP or UDP do.

* Datagrams arrive reassembled (RFC 1122 3.2.1.4: reassembly is IP's).
* Every datagram passed up is destined for this host (RFC 1122 3.2.1.3: "A
  host MUST silently discard an incoming datagram that is not destined for the
  host").
* IP gives the specific-destination address with each datagram (RFC 1122
  3.2.1.3: for a broadcast or multicast destination it is "an IP address
  assigned to the physical interface on which the datagram arrived").
* IP drops invalid sources that only IP can recognize: directed broadcasts
  need the address masks, and 127/8 from outside needs the interface. RFC 1122
  3.2.1.3 and 4.1.3.6 let this be done "by UDP or by the IP layer". UDP itself
  discards the sources it can recognize from the address alone (`invalidSource`).
* `Datagram.replyAllowed` is IP's verdict on the RFC 1122 3.2.2 cases that UDP
  cannot see: link-layer broadcast, a source that is not a single host
  (zero, loopback, directed broadcast, Class E), and ICMP rate limits. UDP adds
  the destination check it can do itself (`groupDestination`).
* On sending, IP builds any IPv6 Routing header. The destination UDP puts in
  the pseudo-header is the final destination, as RFC 8200 8.1 requires: on
  sending it is the destination the application names, on receipt it is the
  IPv6 Destination Address field that IP passes up.
* IP passes up every ICMP error about a UDP datagram this host sent, with the
  quoted part of that datagram (RFC 1122 4.1.3.3 "receives from the IP layer").
* `State.addresses` lists this host's unicast addresses (RFC 1122 3.2.1.3: the
  source "MUST be one of its own IP addresses (but not a broadcast or
  multicast address)"). IP fixes this list; the engine only reads it.

## Left out, with the reason

* RFC 1122 4.1.4's GET_MAXSIZES() and ADVISE_DELIVPROB(): these are IP-layer
  services (RFC 1122 3.4) that the application calls on IP directly. UDP adds
  nothing to them.
* RFC 8200 8.1 zero-checksum mode for tunnels (RFC 6936): not used by stock
  clients or servers. An IPv6 send with checksums off is refused instead.
* RFC 1122 4.1.3.1 refers to TCP's well-known port rules (4.2.2.1). Which
  application may bind which port is the integrator's policy, not UDP's.
* Socket-API extras that no UDP RFC states: connect() filters, port sharing
  (SO_REUSEADDR), multicast group membership (IGMP/MLD are IP's).

## Choices the RFCs leave open, stated as choices

* Ephemeral ports: any free port in 49152..65535 (RFC 6335 section 6 range).
* Receive buffering: each binding holds unread datagrams up to `receiveBuffer`
  octets; beyond that a datagram is dropped and counted (RFC 1122 4.1.1: UDP
  offers "non-guaranteed datagram delivery"). ICMP errors are never dropped at
  a bound endpoint, since RFC 1122 4.1.3.3 says UDP MUST pass "all" of them.
* Port Unreachable is a SHOULD (RFC 1122 4.1.3.1); `reportUnreachable` turns it
  on. One report waits at a time; others while it waits are dropped and counted.
* Checksum control (RFC 1122 4.1.3.4 MAY): a sender may turn checksums off over
  IPv4 (on by default); a receiver may require them (`requireChecksum`).
* Logging (RFC 8200 8.1 "should log the error"): every discard is counted under
  its own reason in `drops`, so an IPv6 zero checksum is told apart.
* One command waits at a time; its answer comes back on `drainAnswer`.
-/

/-! ## Wire values -/

/-- An octet. RFC 768 data is octets. -/
abbrev Octet := Fin 256

/-- A 16-bit field: ports, length and checksum (RFC 768 Fields). -/
abbrev Word := Fin 65536

/-- An IPv4 address is 32 bits (RFC 768 pseudo-header), an IPv6 address 128 bits
(RFC 8200 8.1). -/
inductive Address where
  | v4 (octets : List Octet) (four : octets.length = 4)
  | v6 (octets : List Octet) (sixteen : octets.length = 16)
  deriving DecidableEq

def Address.octets : Address → List Octet
  | .v4 o _ => o
  | .v6 o _ => o

def Address.isV4 : Address → Bool
  | .v4 _ _ => true
  | .v6 _ _ => false

def sameFamily (a b : Address) : Bool := a.isV4 == b.isV4

/-- A multicast or limited-broadcast address: IPv4 Class D (RFC 1122 3.2.1.3)
and 255.255.255.255 (case (c)), IPv6 ff00::/8 (RFC 4291 2.7). -/
def groupDestination : Address → Bool
  | .v4 o _ =>
      (match o.head? with
       | some first => 224 ≤ first.val && first.val ≤ 239
       | none => false) ||
      o.all (fun x => x.val == 255)
  | .v6 o _ =>
      match o.head? with
      | some first => first.val == 255
      | none => false

/-- RFC 1122 4.1.3.6: a source "(e.g., a broadcast or multicast address) must be
discarded by UDP or by the IP layer". These are the invalid sources UDP can
recognize from the address alone. -/
def invalidSource (a : Address) : Bool := groupDestination a

/-- RFC 768 Checksum: 16-bit words, padded "with zero octets at the end (if
necessary) to make a multiple of two octets". -/
def word (high low : Octet) : Nat := 256 * high.val + low.val

def words : List Octet → Nat
  | [] => 0
  | [high] => 256 * high.val
  | high :: low :: rest => word high low + words rest

/-- A 16-bit value written as two octets, high first (network order). -/
def octets (n : Word) : List Octet :=
  [⟨n.val / 256 % 256, Nat.mod_lt _ (by decide)⟩, ⟨n.val % 256, Nat.mod_lt _ (by decide)⟩]

/-! ## Headers and checksums (RFC 768, RFC 8200 8.1) -/

/-- RFC 768 header: source port, destination port, length, checksum. -/
structure Header where
  sourcePort : Nat
  destinationPort : Nat
  length : Nat
  checksum : Nat
  deriving DecidableEq

def header : List Octet → Option Header
  | a :: b :: c :: d :: e :: f :: g :: h :: _ =>
      some ⟨word a b, word c d, word e f, word g h⟩
  | _ => none

/-- The pseudo-header sum. RFC 768: source, destination, zero, protocol (17),
UDP length. RFC 8200 8.1: the same with 128-bit addresses, a 32-bit length
that is the UDP Length field, and next header 17. Over IPv6 the length's high
word is zero (the length fits in 16 bits) and zero + next header is one word
of value 17, so both families add the same words. -/
def pseudoSum (source destination : Address) (length : Nat) : Nat :=
  words source.octets + words destination.octets + 17 + length

/-- The ones'-complement test. The one's complement sum of the pseudo-header and
the whole datagram, checksum field included, is all ones exactly when the
plain sum is a positive multiple of 65535. The sum is never zero here because
it includes a nonzero checksum. -/
def sumChecks (source destination : Address) (datagram : List Octet) (length : Nat) : Prop :=
  (pseudoSum source destination length + words datagram) % 65535 = 0

instance (s d : Address) (b : List Octet) (n : Nat) : Decidable (sumChecks s d b n) :=
  inferInstanceAs (Decidable (_ = _))

/-! ## Inputs from IP -/

/-- A datagram IP passes up. `destination` is the IP header's destination;
`specificDestination` is RFC 1122 3.2.1.3's specific-destination address.
`options` are the IP options as received, opaque (RFC 1122 4.1.3.2 DISCUSSION:
UDP "should not make any assumptions about the format or content of options").
`tos` is the received TOS / Traffic Class. -/
structure Datagram where
  source : Address
  destination : Address
  specificDestination : Address
  bytes : List Octet
  options : List Octet
  tos : Octet
  replyAllowed : Bool
  deriving DecidableEq

/-- An ICMP error IP received about a datagram this host sent (RFC 1122
4.1.3.3). `quoted` starts at the original UDP header; ICMP quotes at least its
first 8 octets (RFC 792, RFC 4443 3). `localAddress` and `remote` are the original
datagram's source and destination. -/
structure IcmpError where
  type : Octet
  code : Octet
  localAddress : Address
  remote : Address
  quoted : List Octet
  deriving DecidableEq

inductive IpInput where
  | datagram (d : Datagram)
  | icmp (e : IcmpError)
  deriving DecidableEq

/-! ## Commands from applications -/

/-- An endpoint. `address = none` is a wildcard over every local address (RFC
768 Fields: the destination port "has a meaning within the context of a
particular internet destination address", so a binding may name one). -/
structure Binding where
  address : Option Address
  port : Word
  deriving DecidableEq

/-- RFC 768 User Interface: a send specifies "the data, source and destination
ports and addresses". RFC 1122 4.1.3.5: the source address may be left
unspecified (`none`). RFC 1122 4.1.3.2 and 4.1.4: the application sets IP
options, TTL and TOS, passed to IP as given (`none` leaves IP's default).
RFC 1122 4.1.3.4: checksumming defaults to on. -/
structure Send where
  source : Option Address
  destination : Address
  sourcePort : Word
  destinationPort : Word
  payload : List Octet
  options : List Octet := []
  ttl : Option Octet := none
  tos : Option Octet := none
  checksum : Bool := true
  deriving DecidableEq

inductive Command where
  /-- RFC 768 User Interface: "the creation of new receive ports". Port 0 asks
  for an ephemeral port. -/
  | bind (address : Option Address) (port : Word)
  | unbind (b : Binding)
  | send (c : Send)
  deriving DecidableEq

inductive BindError where
  | addressNotLocal
  | inUse
  | noEphemeral
  deriving DecidableEq

inductive SendError where
  /-- Length is a 16-bit field counting header and data (RFC 768 Fields). -/
  | tooLong
  /-- RFC 8200 8.1: an IPv6 node "must compute a UDP checksum". -/
  | checksumRequired
  | familyMismatch
  /-- RFC 1122 4.1.3.6: the source "MUST be (one of) the IP address(es) of the
  host". -/
  | sourceNotLocal
  /-- RFC 1122 4.1.3.5: no local address of the destination's family to choose. -/
  | noSourceAddress
  deriving DecidableEq

/-! ## Outputs -/

/-- RFC 1122 4.1.3.5: the chosen source "SHOULD" be reported up, so a send's
answer carries it. -/
inductive Answer where
  | bound (address : Option Address) (port : Word) (result : Except BindError Binding)
  | sent (result : Except SendError Address)

/-- RFC 768 User Interface: receive returns "the data octets and an indication
of source port and source address". RFC 1122 4.1.3.5: the specific-destination
address is passed up. RFC 1122 4.1.3.2: options passed up. RFC 1122 4.1.4: TOS
passed up (MAY). `checksummed` is false for an IPv4 datagram sent without one. -/
structure Received where
  source : Address
  sourcePort : Nat
  destination : Address
  specificDestination : Address
  destinationPort : Nat
  payload : List Octet
  options : List Octet
  tos : Octet
  checksummed : Bool
  deriving DecidableEq

/-- RFC 1122 4.1.3.3: the ICMP error passed up, with the endpoint it concerns. -/
structure IcmpReport where
  type : Octet
  code : Octet
  localAddress : Address
  localPort : Nat
  remote : Address
  remotePort : Nat
  deriving DecidableEq

inductive Delivery where
  | datagram (r : Received)
  | icmpError (e : IcmpReport)
  deriving DecidableEq

/-- What goes to IP for one send: addresses, the UDP datagram, and RFC 1122
4.1.4's options, TTL and TOS "passed transparently to the IP layer". -/
structure Outgoing where
  source : Address
  destination : Address
  bytes : List Octet
  options : List Octet
  ttl : Option Octet
  tos : Option Octet
  deriving DecidableEq

inductive IpOutput where
  | send (o : Outgoing)
  /-- RFC 1122 4.1.3.1: ask IP to send ICMP Port Unreachable for this datagram. -/
  | portUnreachable (original : Datagram)
  deriving DecidableEq

/-- Why a datagram, ICMP error or report was discarded. -/
inductive DropReason where
  | familyMismatch
  | invalidSource
  | short
  | badLength
  | ipv6ZeroChecksum
  | noChecksum
  | badChecksum
  | full
  | noPort
  | reportWaiting
  | icmpShort
  | icmpNoPort
  deriving DecidableEq

/-! ## State -/

inductive IpTurn where
  | send
  | report
  deriving DecidableEq

structure State where
  /-- This host's unicast addresses, fixed by IP. -/
  addresses : List Address
  bound : List Binding
  /-- Unread deliveries per binding, oldest first. -/
  inbox : Binding → List Delivery
  receiveBuffer : Nat
  reportUnreachable : Bool
  requireChecksum : Bool
  answer : Option Answer
  pending : Option Outgoing
  report : Option Datagram
  /-- Which kind of IP output goes first when both wait. -/
  ipTurn : IpTurn
  drops : DropReason → Nat

def initial (addresses : List Address) (receiveBuffer : Nat)
    (reportUnreachable requireChecksum : Bool) : State :=
  { addresses, bound := [], inbox := fun _ => [], receiveBuffer, reportUnreachable,
    requireChecksum, answer := none, pending := none, report := none,
    ipTurn := .send, drops := fun _ => 0 }

def drop (s : State) (r : DropReason) : State :=
  { s with drops := fun x => if x = r then s.drops x + 1 else s.drops x }

def enqueue (s : State) (b : Binding) (d : Delivery) : State :=
  { s with inbox := fun x => if x = b then s.inbox x ++ [d] else s.inbox x }

def userRoom (s : State) : Bool := s.pending.isNone && s.answer.isNone

/-- Octets held by a binding's unread datagrams, headers included, so empty
datagrams also take room. -/
def used (s : State) (b : Binding) : Nat :=
  ((s.inbox b).map (fun
    | .datagram r => r.payload.length + 8
    | .icmpError _ => 0)).sum

/-- Demultiplexing: an exact binding first, then a wildcard (RFC 768 Fields). -/
def lookup (s : State) (address : Address) (port : Nat) : Option Binding :=
  match s.bound.find? (fun b => b.address == some address && b.port.val == port) with
  | some b => some b
  | none => s.bound.find? (fun b => b.address.isNone && b.port.val == port)

/-! ## Receiving (RFC 768, RFC 8200 8.1, RFC 1122 4.1.3) -/

/-- Validation of a datagram from IP, with the first failing reason.
* RFC 768 Fields: "the minimum value of the length is eight", and the Length
  covers header and data, so it cannot exceed the octets received.
* RFC 8200 8.1: "IPv6 receivers must discard UDP packets containing a zero
  checksum".
* RFC 768 Fields / RFC 1122 4.1.3.4: zero means no checksum over IPv4; the
  receiver MAY require one.
* RFC 1122 4.1.3.4: "a checksum that is non-zero and invalid, UDP MUST silently
  discard". -/
def validate (requireChecksum : Bool) (p : Datagram) : Except DropReason Header :=
  if ¬sameFamily p.source p.destination then .error .familyMismatch
  else if invalidSource p.source then .error .invalidSource
  else match header p.bytes with
    | none => .error .short
    | some h =>
      if h.length < 8 ∨ p.bytes.length < h.length then .error .badLength
      else if h.checksum = 0 then
        if ¬p.source.isV4 then .error .ipv6ZeroChecksum
        else if requireChecksum then .error .noChecksum
        else .ok h
      else if sumChecks p.source p.destination (p.bytes.take h.length) h.length then .ok h
      else .error .badChecksum

def received (p : Datagram) (h : Header) : Received :=
  { source := p.source, sourcePort := h.sourcePort, destination := p.destination,
    specificDestination := p.specificDestination, destinationPort := h.destinationPort,
    payload := (p.bytes.take h.length).drop 8, options := p.options, tos := p.tos,
    checksummed := h.checksum ≠ 0 }

/-- RFC 1122 4.1.3.1 SHOULD, under RFC 1122 3.2.2's MUST NOTs: no ICMP error for
a datagram to a broadcast or multicast address, nor where IP forbids it. -/
def unreachable (s : State) (p : Datagram) : State :=
  if s.reportUnreachable && p.replyAllowed && !groupDestination p.destination then
    if s.report.isNone then { s with report := some p } else drop s .reportWaiting
  else drop s .noPort

def receive (s : State) (p : Datagram) : State :=
  match validate s.requireChecksum p with
  | .error r => drop s r
  | .ok h =>
    let r := received p h
    match lookup s p.specificDestination h.destinationPort with
    | some b =>
      if s.receiveBuffer < used s b + r.payload.length + 8 then drop s .full
      else enqueue s b (.datagram r)
    | none => unreachable s p

/-- RFC 1122 4.1.3.3: "UDP MUST pass to the application layer all ICMP error
messages that it receives from the IP layer." The endpoint is the original
datagram's source address and source port. With no binding there is no
application to pass it to. -/
def receiveIcmp (s : State) (e : IcmpError) : State :=
  match e.quoted with
  | a :: b :: c :: d :: _ =>
    let report : IcmpReport :=
      { type := e.type, code := e.code, localAddress := e.localAddress, localPort := word a b,
        remote := e.remote, remotePort := word c d }
    match lookup s e.localAddress report.localPort with
    | some k => enqueue s k (.icmpError report)
    | none => drop s .icmpNoPort
  | _ => drop s .icmpShort

def ipInput (s : State) : IpInput → State
  | .datagram p => receive s p
  | .icmp e => receiveIcmp s e

/-! ## Commands -/

def ephemeral (port : Word) : Prop := 49152 ≤ port.val

/-- Two bindings on one port overlap when either is a wildcard or they name
the same address. -/
def conflicts (s : State) (b : Binding) : Bool :=
  s.bound.any (fun x => x.port == b.port &&
    (x.address.isNone || b.address.isNone || x.address == b.address))

/-- A named address that is not one of this host's. -/
def foreign (s : State) : Option Address → Bool
  | some a => decide (a ∉ s.addresses)
  | none => false

/-- The allowed answers to a bind. A named port is granted exactly when free; a
port 0 request gets any free ephemeral port, and fails only when none is free. -/
def BindResult (s : State) (address : Option Address) (port : Word)
    (result : Except BindError Binding) : Prop :=
  if foreign s address then
    result = .error .addressNotLocal
  else if port.val ≠ 0 then
    result = if conflicts s ⟨address, port⟩ then .error .inUse else .ok ⟨address, port⟩
  else
    (∃ p, ephemeral p ∧ conflicts s ⟨address, p⟩ = false ∧ result = .ok ⟨address, p⟩) ∨
    ((∀ p, ephemeral p → conflicts s ⟨address, p⟩ = true) ∧ result = .error .noEphemeral)

def bind (s : State) (address : Option Address) (port : Word)
    (result : Except BindError Binding) : State :=
  { s with
    bound := (match result with | .ok b => [b] | .error _ => []) ++ s.bound,
    answer := some (.bound address port result) }

/-- Unbinding discards what the binding still holds. -/
def unbind (s : State) (b : Binding) : State :=
  { s with
    bound := s.bound.filter (fun x => x != b),
    inbox := fun x => if x = b then [] else s.inbox x }

/-- The allowed answers to a send, errors in this order. A named source must be
local and of the destination's family. An unspecified source becomes any local
address of that family (RFC 1122 4.1.3.5 "the networking software will choose
an appropriate source address"). -/
def SendResult (s : State) (c : Send) (result : Except SendError Address) : Prop :=
  if c.payload.length + 8 > 65535 then result = .error .tooLong
  else if c.checksum = false ∧ c.destination.isV4 = false then
    result = .error .checksumRequired
  else match c.source with
    | some a =>
      result =
        if sameFamily a c.destination = false then .error .familyMismatch
        else if a ∉ s.addresses then .error .sourceNotLocal
        else .ok a
    | none =>
      (∃ a, a ∈ s.addresses ∧ sameFamily a c.destination = true ∧ result = .ok a) ∨
      ((∀ a ∈ s.addresses, sameFamily a c.destination = false) ∧
        result = .error .noSourceAddress)

/-- The datagram for a send from `source`. RFC 768: the checksum is the one's
complement of the one's complement sum, so it is 65535 minus the sum mod 65535;
this is never 0, so a computed zero goes out as all ones (RFC 768, RFC 8200
8.1). With checksums off (IPv4 only) the field is 0 (RFC 768). -/
def datagramFor (c : Send) (source : Address) : List Octet :=
  let length := c.payload.length + 8
  let sum := pseudoSum source c.destination length + c.sourcePort.val +
    c.destinationPort.val + length + words c.payload
  let checksum := if c.checksum then 65535 - sum % 65535 else 0
  octets c.sourcePort ++ octets c.destinationPort ++ octets ⟨length % 65536, Nat.mod_lt _ (by decide)⟩ ++
    octets ⟨checksum % 65536, Nat.mod_lt _ (by decide)⟩ ++ c.payload

def outgoing (c : Send) (source : Address) : Outgoing :=
  { source, destination := c.destination, bytes := datagramFor c source,
    options := c.options, ttl := c.ttl, tos := c.tos }

def send (s : State) (c : Send) (result : Except SendError Address) : State :=
  { s with
    pending := (match result with | .ok a => some (outgoing c a) | .error _ => none),
    answer := some (.sent result) }

/-! ## Outputs -/

/-- Pending sends and Port Unreachable reports take turns when both wait, so
neither starves the other. -/
def ipOutput (s : State) : Option IpOutput × State :=
  match s.pending, s.report, s.ipTurn with
  | some o, some _, .send => (some (.send o), { s with pending := none, ipTurn := .report })
  | some _, some r, .report =>
      (some (.portUnreachable r), { s with report := none, ipTurn := .send })
  | some o, none, _ => (some (.send o), { s with pending := none, ipTurn := .report })
  | none, some r, _ => (some (.portUnreachable r), { s with report := none, ipTurn := .send })
  | none, none, _ => (none, s)

/-- Each binding delivers in arrival order; bindings are read independently. -/
def userOutput (s : State) (b : Binding) : Option Delivery × State :=
  match s.inbox b with
  | d :: rest => (some d, { s with inbox := fun x => if x = b then rest else s.inbox x })
  | [] => (none, s)

def answerOutput (s : State) : Option Answer × State :=
  (s.answer, { s with answer := none })

/-! ## Transitions -/

inductive Action where
  | ipStep (input : Option IpInput)
  | userStep (input : Option Command)
  | drainUser (b : Binding)
  | drainAnswer
  | drainIp

inductive Observation where
  | stepped (consumed : Bool)
  | delivery (b : Binding) (output : Option Delivery)
  | answer (output : Option Answer)
  | ip (output : Option IpOutput)

inductive Transition : State → Action → Observation → State → Prop where
  | ipEmpty (s : State) : Transition s (.ipStep none) (.stepped false) s
  | ipInput (s : State) (i : IpInput) :
      Transition s (.ipStep (some i)) (.stepped true) (ipInput s i)
  | userEmpty (s : State) : Transition s (.userStep none) (.stepped false) s
  | userFull (s : State) (c : Command) (busy : userRoom s = false) :
      Transition s (.userStep (some c)) (.stepped false) s
  | userBind (s : State) (address : Option Address) (port : Word)
      (result : Except BindError Binding)
      (room : userRoom s = true) (allowed : BindResult s address port result) :
      Transition s (.userStep (some (.bind address port))) (.stepped true)
        (bind s address port result)
  | userUnbind (s : State) (b : Binding) (room : userRoom s = true) :
      Transition s (.userStep (some (.unbind b))) (.stepped true) (unbind s b)
  | userSend (s : State) (c : Send) (result : Except SendError Address)
      (room : userRoom s = true) (allowed : SendResult s c result) :
      Transition s (.userStep (some (.send c))) (.stepped true) (send s c result)
  | drainUser (s : State) (b : Binding) :
      Transition s (.drainUser b) (.delivery b (userOutput s b).1) (userOutput s b).2
  | drainAnswer (s : State) :
      Transition s .drainAnswer (.answer (answerOutput s).1) (answerOutput s).2
  | drainIp (s : State) :
      Transition s .drainIp (.ip (ipOutput s).1) (ipOutput s).2

/-- A finite run: the actions taken, what each showed, and where it ends. -/
inductive Run : State → List Action → List Observation → State → Prop where
  | nil (s : State) : Run s [] [] s
  | cons {s s' s'' : State} {a : Action} {o : Observation} {as : List Action}
      {os : List Observation} :
      Transition s a o s' → Run s' as os s'' → Run s (a :: as) (o :: os) s''

def Action.isDrainIp : Action → Bool
  | .drainIp => true
  | _ => false

def Action.drains (b : Binding) : Action → Bool
  | .drainUser x => x == b
  | _ => false

def Action.unbinds (b : Binding) : Action → Bool
  | .userStep (some (.unbind x)) => x == b
  | _ => false

/-! ## Theorems: receiving -/

theorem bad_checksum_silent (s : State) (p : Datagram)
    (bad : validate s.requireChecksum p = .error .badChecksum) :
    receive s p = drop s .badChecksum := by
  simp [receive, bad]

theorem ipv6_zero_checksum_dropped (s : State) (p : Datagram) (h : Header)
    (family : sameFamily p.source p.destination = true)
    (valid : invalidSource p.source = false) (parsed : header p.bytes = some h)
    (lengthOk : ¬(h.length < 8 ∨ p.bytes.length < h.length))
    (v6 : p.source.isV4 = false) (zero : h.checksum = 0) :
    receive s p = drop s .ipv6ZeroChecksum := by
  simp [receive, validate, family, valid, parsed, lengthOk, v6, zero]

theorem ipv4_zero_checksum_accepted (r : Bool) (p : Datagram) (h : Header)
    (family : sameFamily p.source p.destination = true)
    (valid : invalidSource p.source = false) (parsed : header p.bytes = some h)
    (lengthOk : ¬(h.length < 8 ∨ p.bytes.length < h.length))
    (v4 : p.source.isV4 = true) (zero : h.checksum = 0) (optional : r = false) :
    validate r p = .ok h := by
  simp [validate, family, valid, parsed, lengthOk, v4, zero, optional]

theorem short_length_dropped (r : Bool) (p : Datagram) (h : Header)
    (family : sameFamily p.source p.destination = true)
    (valid : invalidSource p.source = false) (parsed : header p.bytes = some h)
    (short : h.length < 8) : validate r p = .error .badLength := by
  simp [validate, family, valid, parsed, short]

theorem invalid_source_dropped (r : Bool) (p : Datagram)
    (family : sameFamily p.source p.destination = true)
    (invalid : invalidSource p.source = true) : validate r p = .error .invalidSource := by
  simp [validate, family, invalid]

theorem validated_length (r : Bool) (p : Datagram) (h : Header)
    (ok : validate r p = .ok h) : 8 ≤ h.length ∧ h.length ≤ p.bytes.length := by
  unfold validate at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  next h' parsed =>
    split at ok
    · cases ok
    next lengthOk =>
      have : 8 ≤ h'.length ∧ h'.length ≤ p.bytes.length := by omega
      split at ok
      · split at ok
        · cases ok
        split at ok
        · cases ok
        cases ok; exact this
      split at ok
      · cases ok; exact this
      · cases ok

theorem bound_delivery (s : State) (p : Datagram) (h : Header) (b : Binding)
    (valid : validate s.requireChecksum p = .ok h)
    (found : lookup s p.specificDestination h.destinationPort = some b)
    (room : ¬s.receiveBuffer < used s b + (received p h).payload.length + 8) :
    receive s p = enqueue s b (.datagram (received p h)) := by
  simp [receive, valid, found, room]

theorem full_binding_drops (s : State) (p : Datagram) (h : Header) (b : Binding)
    (valid : validate s.requireChecksum p = .ok h)
    (found : lookup s p.specificDestination h.destinationPort = some b)
    (full : s.receiveBuffer < used s b + (received p h).payload.length + 8) :
    receive s p = drop s .full := by
  simp [receive, valid, found, full]

theorem port_unreachable_stored (s : State) (p : Datagram) (h : Header)
    (valid : validate s.requireChecksum p = .ok h)
    (unbound : lookup s p.specificDestination h.destinationPort = none)
    (reports : s.reportUnreachable = true) (allowed : p.replyAllowed = true)
    (unicast : groupDestination p.destination = false) (free : s.report = none) :
    receive s p = { s with report := some p } := by
  simp [receive, valid, unbound, unreachable, reports, allowed, unicast, free]

/-- RFC 1122 3.2.2: no ICMP error for a datagram sent to a broadcast or
multicast address. -/
theorem no_unreachable_for_group (s : State) (p : Datagram) (h : Header)
    (valid : validate s.requireChecksum p = .ok h)
    (unbound : lookup s p.specificDestination h.destinationPort = none)
    (group : groupDestination p.destination = true) :
    receive s p = drop s .noPort := by
  simp [receive, valid, unbound, unreachable, group]

theorem no_unreachable_when_forbidden (s : State) (p : Datagram) (h : Header)
    (valid : validate s.requireChecksum p = .ok h)
    (unbound : lookup s p.specificDestination h.destinationPort = none)
    (forbidden : p.replyAllowed = false) :
    receive s p = drop s .noPort := by
  simp [receive, valid, unbound, unreachable, forbidden]

/-- RFC 1122 4.1.3.5: the specific-destination address is passed up. -/
theorem delivery_names_destination (p : Datagram) (h : Header) :
    (received p h).specificDestination = p.specificDestination ∧
      (received p h).source = p.source ∧ (received p h).options = p.options := by
  simp [received]

theorem icmp_passed_up (s : State) (e : IcmpError) (a b c d : Octet) (rest : List Octet)
    (k : Binding) (quoted : e.quoted = a :: b :: c :: d :: rest)
    (found : lookup s e.localAddress (word a b) = some k) :
    receiveIcmp s e = enqueue s k (.icmpError
      { type := e.type, code := e.code, localAddress := e.localAddress, localPort := word a b,
        remote := e.remote, remotePort := word c d }) := by
  simp [receiveIcmp, quoted, found]

theorem receive_keeps_command_room (s : State) (i : IpInput) :
    userRoom (ipInput s i) = userRoom s := by
  cases i with
  | datagram p =>
    simp only [ipInput, receive]
    split
    · rfl
    · split
      · split <;> rfl
      · simp only [unreachable]; split
        · split <;> rfl
        · rfl
  | icmp e =>
    simp only [ipInput, receiveIcmp]
    split
    · split <;> rfl
    · rfl

/-! ## Theorems: commands -/

theorem bind_named_in_use (s : State) (address : Option Address) (port : Word)
    (result : Except BindError Binding) (isLocal : ∀ a, address = some a → a ∈ s.addresses)
    (named : port.val ≠ 0) (taken : conflicts s ⟨address, port⟩ = true)
    (allowed : BindResult s address port result) : result = .error .inUse := by
  unfold BindResult at allowed
  cases address with
  | none => simp_all [foreign]
  | some a => simp_all [foreign]

theorem bind_ephemeral_free (s : State) (address : Option Address) (b : Binding)
    (allowed : BindResult s address ⟨0, by decide⟩ (.ok b)) :
    ephemeral b.port ∧ conflicts s b = false ∧ b.address = address := by
  unfold BindResult at allowed
  by_cases hx : foreign s address = true
  · rw [if_pos hx] at allowed; cases allowed
  rw [if_neg hx, if_neg (by simp)] at allowed
  rcases allowed with ⟨p, eph, free, eq⟩ | ⟨_, bad⟩
  · cases eq; exact ⟨eph, free, rfl⟩
  · cases bad

theorem send_source_local (s : State) (c : Send) (a : Address)
    (allowed : SendResult s c (.ok a)) :
    a ∈ s.addresses ∧ sameFamily a c.destination = true := by
  unfold SendResult at allowed
  split at allowed
  · cases allowed
  split at allowed
  · cases allowed
  split at allowed
  · next src _ =>
    split at allowed
    · cases allowed
    split at allowed
    · cases allowed
    next fam nl =>
      cases allowed
      exact ⟨Classical.not_not.mp nl, by simpa using fam⟩
  · rcases allowed with ⟨a', mem, fam, eq⟩ | ⟨_, bad⟩
    · cases eq; exact ⟨mem, fam⟩
    · cases bad

theorem oversize_send_refused (s : State) (c : Send) (r : Except SendError Address)
    (large : c.payload.length + 8 > 65535) (allowed : SendResult s c r) :
    r = .error .tooLong := by
  simp_all [SendResult]

theorem held_command_waits (s s' : State) (c : Command) (o : Observation)
    (busy : userRoom s = false) (t : Transition s (.userStep (some c)) o s') : s' = s := by
  cases t <;> simp_all

/-! ## Theorems: what is sent is what is received (RFC 768, RFC 8200 8.1) -/

theorem word_octets (n : Word) (rest : List Octet) :
    words (octets n ++ rest) = n.val + words rest := by
  simp only [octets, List.cons_append, List.nil_append, words, word]
  have := n.isLt
  omega

theorem header_datagramFor (c : Send) (a : Address) :
    header (datagramFor c a) = some
      ⟨c.sourcePort.val, c.destinationPort.val, (c.payload.length + 8) % 65536,
        (if c.checksum then 65535 - (pseudoSum a c.destination (c.payload.length + 8) +
          c.sourcePort.val + c.destinationPort.val + (c.payload.length + 8) +
          words c.payload) % 65535 else 0) % 65536⟩ := by
  simp only [datagramFor, octets, List.cons_append, List.nil_append, header, word,
    Header.mk.injEq, Option.some.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- A datagram built by `datagramFor` passes the receiver's checks and carries
the sender's ports, length and payload. Sender and receiver agree on the
checksum, and the checksum field is never 0 when checksums are on. -/
theorem sent_datagram_received (c : Send) (a : Address) (d : Datagram) (r : Bool)
    (fits : c.payload.length + 8 ≤ 65535) (on : c.checksum = true)
    (family : sameFamily a c.destination = true) (valid : invalidSource a = false)
    (src : d.source = a) (dst : d.destination = c.destination)
    (bytes : d.bytes = datagramFor c a) :
    ∃ h, validate r d = .ok h ∧ h.sourcePort = c.sourcePort.val ∧
      h.destinationPort = c.destinationPort.val ∧ h.length = c.payload.length + 8 ∧
      h.checksum ≠ 0 ∧ (received d h).payload = c.payload := by
  generalize hT : pseudoSum a c.destination (c.payload.length + 8) + c.sourcePort.val +
    c.destinationPort.val + (c.payload.length + 8) + words c.payload = T
  have hdr := header_datagramFor c a
  simp only [on, ↓reduceIte, hT] at hdr
  have lmod : (c.payload.length + 8) % 65536 = c.payload.length + 8 := by omega
  have cmod : (65535 - T % 65535) % 65536 = 65535 - T % 65535 := by omega
  rw [lmod, cmod] at hdr
  have len : (datagramFor c a).length = c.payload.length + 8 := by
    simp [datagramFor, octets] <;> omega
  have w : words (datagramFor c a) = c.sourcePort.val + c.destinationPort.val +
      (c.payload.length + 8) % 65536 + (65535 - T % 65535) % 65536 + words c.payload := by
    simp only [datagramFor, on, ↓reduceIte, List.append_assoc, word_octets, hT]
    omega
  rw [lmod, cmod] at w
  have sum : sumChecks a c.destination (datagramFor c a) (c.payload.length + 8) := by
    unfold sumChecks
    rw [w]
    omega
  have fam' : sameFamily d.source d.destination = true := by rw [src, dst]; exact family
  have v' : invalidSource d.source = false := by rw [src]; exact valid
  refine ⟨⟨c.sourcePort.val, c.destinationPort.val, c.payload.length + 8, 65535 - T % 65535⟩,
    ?_, rfl, rfl, rfl, ?_, ?_⟩
  · have notShort : ¬(c.payload.length + 8 < 8 ∨ c.payload.length + 8 < c.payload.length + 8) := by
      omega
    have nz : (65535 - T % 65535 = 0) = False := by
      apply propext; constructor
      · intro h; omega
      · intro h; exact h.elim
    have sum' : sumChecks d.source d.destination
        ((datagramFor c a).take (c.payload.length + 8)) (c.payload.length + 8) := by
      rw [src, dst, List.take_of_length_le (by omega)]; exact sum
    simp only [validate, fam', v', bytes, hdr, len, notShort, nz, sum',
      if_false, if_true, Bool.not_eq_true, Bool.false_eq_true, not_true_eq_false]
  · show 65535 - T % 65535 ≠ 0
    omega
  · simp only [received, bytes]
    simp [datagramFor, octets]

/-! ## Theorems: liveness

The environment drains: IP takes output when it can send (`drainIp`), and an
application that wants its data reads its binding (`drainUser`). These are the
fairness assumptions, and they are the environment's choices: UDP cannot make
IP send or an application read. Given them, nothing waits forever. -/

theorem not_drainIp_keeps_report (s s' : State) (a : Action) (o : Observation) (r : Datagram)
    (t : Transition s a o s') (notIp : a.isDrainIp = false) (has : s.report = some r) :
    s'.report = some r ∧ s'.ipTurn = s.ipTurn := by
  cases t with
  | ipInput i =>
    cases i with
    | datagram p =>
      simp only [ipInput, receive]
      split
      · simp [drop, has]
      · split
        · split
          · simp [drop, has]
          · simp [enqueue, has]
        · simp only [unreachable]
          split
          · split
            · simp_all
            · simp [drop, has]
          · simp [drop, has]
    | icmp e =>
      simp only [ipInput, receiveIcmp]
      split
      · split
        · simp [enqueue, has]
        · simp [drop, has]
      · simp [drop, has]
  | userBind => simp [bind, has]
  | userUnbind => simp [unbind, has]
  | userSend => simp [send, has]
  | drainUser b =>
    simp only [userOutput]; split <;> simp [has]
  | drainAnswer => simp [answerOutput, has]
  | drainIp => simp [Action.isDrainIp] at notIp
  | _ => exact ⟨has, rfl⟩

theorem not_drainIp_keeps_pending (s s' : State) (a : Action) (o : Observation)
    (out : Outgoing) (t : Transition s a o s') (notIp : a.isDrainIp = false)
    (has : s.pending = some out) : s'.pending = some out ∧ s'.ipTurn = s.ipTurn := by
  have busy : userRoom s = false := by simp [userRoom, has]
  cases t with
  | ipInput i =>
    cases i with
    | datagram p =>
      simp only [ipInput, receive]
      split
      · simp [drop, has]
      · split
        · split
          · simp [drop, has]
          · simp [enqueue, has]
        · simp only [unreachable]
          split
          · split <;> simp [drop, has]
          · simp [drop, has]
    | icmp e =>
      simp only [ipInput, receiveIcmp]
      split
      · split
        · simp [enqueue, has]
        · simp [drop, has]
      · simp [drop, has]
  | userBind _ _ _ room => simp_all
  | userUnbind _ room => simp_all
  | userSend _ _ room => simp_all
  | drainUser b =>
    simp only [userOutput]; split <;> simp [has]
  | drainAnswer => simp [answerOutput, has]
  | drainIp => simp [Action.isDrainIp] at notIp
  | _ => exact ⟨has, rfl⟩

theorem countP_cons_false {p : Action → Bool} {a : Action} {as : List Action}
    (h : p a = false) : (a :: as).countP p = as.countP p := by
  simp [h]

theorem countP_cons_true {p : Action → Bool} {a : Action} {as : List Action}
    (h : p a = true) : (a :: as).countP p = as.countP p + 1 := by
  simp [h]

/-- A stored Port Unreachable report goes to IP within two `drainIp` steps,
whatever else happens in between. -/
theorem report_sent (s s' : State) (acts : List Action) (obs : List Observation)
    (r : Datagram) (run : Run s acts obs s') (has : s.report = some r)
    (drained : (if s.ipTurn = .report then 1 else 2) ≤ acts.countP Action.isDrainIp) :
    Observation.ip (some (.portUnreachable r)) ∈ obs := by
  induction run with
  | nil s₀ =>
    simp only [List.countP_nil] at drained
    split at drained <;> omega
  | @cons s₀ s₁ s₂ a o as os t rest ih =>
    cases hA : a.isDrainIp with
    | false =>
      have ⟨h1, h2⟩ := not_drainIp_keeps_report s₀ s₁ a o r t hA has
      rw [countP_cons_false hA, ← h2] at drained
      exact List.mem_cons_of_mem _ (ih h1 drained)
    | true =>
      rw [countP_cons_true hA] at drained
      cases t with
      | drainIp =>
        cases hp : s₀.pending with
        | none =>
          have e : (ipOutput s₀).1 = some (.portUnreachable r) := by simp [ipOutput, hp, has]
          rw [e]; exact List.mem_cons_self
        | some out =>
          cases ht : s₀.ipTurn with
          | report =>
            have e : (ipOutput s₀).1 = some (.portUnreachable r) := by
              simp [ipOutput, hp, has, ht]
            rw [e]; exact List.mem_cons_self
          | send =>
            have e : (ipOutput s₀).2.report = some r ∧ (ipOutput s₀).2.ipTurn = .report := by
              simp [ipOutput, hp, has, ht]
            refine List.mem_cons_of_mem _ (ih e.1 ?_)
            rw [e.2, if_pos rfl]
            rw [ht, if_neg (by decide)] at drained
            omega
      | _ => simp [Action.isDrainIp] at hA

/-- An accepted send goes to IP within two `drainIp` steps, however many
reports arrive. -/
theorem send_sent (s s' : State) (acts : List Action) (obs : List Observation)
    (out : Outgoing) (run : Run s acts obs s') (has : s.pending = some out)
    (drained : (if s.ipTurn = .send then 1 else 2) ≤ acts.countP Action.isDrainIp) :
    Observation.ip (some (.send out)) ∈ obs := by
  induction run with
  | nil s₀ =>
    simp only [List.countP_nil] at drained
    split at drained <;> omega
  | @cons s₀ s₁ s₂ a o as os t rest ih =>
    cases hA : a.isDrainIp with
    | false =>
      have ⟨h1, h2⟩ := not_drainIp_keeps_pending s₀ s₁ a o out t hA has
      rw [countP_cons_false hA, ← h2] at drained
      exact List.mem_cons_of_mem _ (ih h1 drained)
    | true =>
      rw [countP_cons_true hA] at drained
      cases t with
      | drainIp =>
        cases hr : s₀.report with
        | none =>
          have e : (ipOutput s₀).1 = some (.send out) := by simp [ipOutput, hr, has]
          rw [e]; exact List.mem_cons_self
        | some rep =>
          cases ht : s₀.ipTurn with
          | send =>
            have e : (ipOutput s₀).1 = some (.send out) := by simp [ipOutput, hr, has, ht]
            rw [e]; exact List.mem_cons_self
          | report =>
            have e : (ipOutput s₀).2.pending = some out ∧ (ipOutput s₀).2.ipTurn = .send := by
              simp [ipOutput, hr, has, ht]
            refine List.mem_cons_of_mem _ (ih e.1 ?_)
            rw [e.2, if_pos rfl]
            rw [ht, if_neg (by decide)] at drained
            omega
      | _ => simp [Action.isDrainIp] at hA


def Grows (s s' : State) (b : Binding) : Prop := ∃ extra, s'.inbox b = s.inbox b ++ extra

theorem grows_refl (s : State) (b : Binding) : Grows s s b := ⟨[], by simp⟩
theorem grows_drop (s : State) (b : Binding) (r : DropReason) : Grows s (drop s r) b :=
  ⟨[], by simp [drop]⟩
theorem grows_enqueue (s : State) (b k : Binding) (d : Delivery) : Grows s (enqueue s k d) b := by
  by_cases e : b = k
  · exact ⟨[d], by simp [enqueue, e]⟩
  · exact ⟨[], by simp [enqueue, e]⟩

theorem ipInput_grows (s : State) (i : IpInput) (b : Binding) : Grows s (ipInput s i) b := by
  cases i with
  | datagram p =>
    simp only [ipInput, receive]
    split
    · exact grows_drop _ _ _
    · split
      · split
        · exact grows_drop _ _ _
        · exact grows_enqueue _ _ _ _
      · simp only [unreachable]
        split
        · split
          · exact ⟨[], by simp⟩
          · exact grows_drop _ _ _
        · exact grows_drop _ _ _
  | icmp e =>
    simp only [ipInput, receiveIcmp]
    split
    · split
      · exact grows_enqueue _ _ _ _
      · exact grows_drop _ _ _
    · exact grows_drop _ _ _

/-- Every step but reading or unbinding `b` only adds to the end of `b`'s
inbox. -/
theorem step_grows (s s' : State) (a : Action) (o : Observation) (b : Binding)
    (t : Transition s a o s') (notDrain : a.drains b = false)
    (notUnbind : a.unbinds b = false) : Grows s s' b := by
  cases t with
  | ipInput i => exact ipInput_grows s i b
  | userBind => exact ⟨[], by simp [bind]⟩
  | userUnbind x =>
    have : x ≠ b := by simpa [Action.unbinds] using notUnbind
    exact ⟨[], by simp [unbind, Ne.symm this]⟩
  | userSend => exact ⟨[], by simp [send]⟩
  | drainUser x =>
    have : x ≠ b := by simpa [Action.drains] using notDrain
    simp only [userOutput]
    split
    · exact ⟨[], by simp [Ne.symm this]⟩
    · exact grows_refl _ _
  | drainAnswer => exact ⟨[], by simp [answerOutput]⟩
  | drainIp =>
    simp only [ipOutput]
    split <;> exact ⟨[], by simp⟩
  | _ => exact grows_refl _ _

/-- A delivery waiting at position `i` of binding `b` reaches the application
within `i + 1` reads of `b`, unless the application unbinds `b`. Arrivals at
other bindings and other traffic cannot hold it back. -/
theorem delivery_read (s s' : State) (acts : List Action) (obs : List Observation)
    (b : Binding) (i : Nat) (d : Delivery) (run : Run s acts obs s')
    (at_ : (s.inbox b)[i]? = some d)
    (kept : ∀ a ∈ acts, a.unbinds b = false)
    (reads : i < acts.countP (Action.drains b)) :
    Observation.delivery b (some d) ∈ obs := by
  induction run generalizing i with
  | nil => simp at reads
  | @cons s₀ s₁ s₂ a o as os t rest ih =>
    have keptA : a.unbinds b = false := kept a (by simp)
    have keptAs : ∀ x ∈ as, x.unbinds b = false := fun x m => kept x (by simp [m])
    cases hA : a.drains b with
    | false =>
      have ⟨extra, g⟩ := step_grows s₀ s₁ a o b t hA keptA
      have lt : i < (s₀.inbox b).length := by
        rcases List.getElem?_eq_some_iff.mp at_ with ⟨h, _⟩; exact h
      have at' : (s₁.inbox b)[i]? = some d := by
        rw [g, List.getElem?_append_left lt]; exact at_
      rw [countP_cons_false hA] at reads
      exact List.mem_cons_of_mem _ (ih i at' keptAs reads)
    | true =>
      cases t with
      | drainUser x =>
        have xb : x = b := by simpa [Action.drains] using hA
        subst xb
        cases hq : s₀.inbox x with
        | nil => simp [hq] at at_
        | cons d₀ tail =>
          cases i with
          | zero =>
            simp [hq] at at_
            simp [userOutput, hq, at_]
          | succ k =>
            refine List.mem_cons_of_mem _ (ih k ?_ keptAs ?_)
            · simp [userOutput, hq]; simpa [hq] using at_
            · rw [countP_cons_true hA] at reads; omega
      | _ => simp [Action.drains] at hA

end UdpSpec
