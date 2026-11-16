import Aeneas

namespace UdpSpec

/- IP supplies reassembled IPv4 or IPv6 datagrams and permission to issue ICMP
errors. UDP validates the wire header (RFC 768; RFC 8200 section 8.1 for the
IPv6 pseudo-header and zero checksum), dispatches bound ports, binds and
releases ports, and sends user datagrams. A received datagram is held until
the application takes it; a send, or an ICMP request, until IP takes it; a
bind's answer until the application takes it. While its place is full a
neighbor's input is not consumed, so nothing held is ever overwritten. There
are no timers. -/

structure Datagram where
  source : List Nat
  destination : List Nat
  bytes : List Nat
  replyAllowed : Bool
  deriving DecidableEq

structure Header where
  source : Nat
  destination : Nat
  length : Nat
  checksum : Nat
  deriving DecidableEq

def word (high low : Nat) : Nat := 256 * high + low

def header : List Nat → Option Header
  | a :: b :: c :: d :: e :: f :: g :: h :: _ =>
      some ⟨word a b, word c d, word e f, word g h⟩
  | _ => none

def words : List Nat → Nat
  | [] => 0
  | [high] => word high 0
  | high :: low :: rest => word high low + words rest

/-- An IPv4 address has 4 octets, an IPv6 address 16. -/
def ipv4 (address : List Nat) : Bool := address.length = 4

def sameFamily (a b : List Nat) : Bool := ipv4 a = ipv4 b

/-- IPv6's 32-bit upper-layer length and next-header fields sum to the same
    words as IPv4's protocol and length, so one sum serves both families. A zero
    checksum means none only over IPv4; over IPv6 it is invalid. -/
def checksumValid (packet : Datagram) (h : Header) : Prop :=
  (h.checksum = 0 ∧ ipv4 packet.source = true) ∨
    (h.checksum ≠ 0 ∧
      (words packet.source + words packet.destination + 17 + h.length +
        words (packet.bytes.take h.length)) % 65535 = 0)

instance (packet : Datagram) (h : Header) : Decidable (checksumValid packet h) :=
  inferInstanceAs (Decidable (_ ∨ _))

def decode (packet : Datagram) : Option Header := do
  let h ← header packet.bytes
  if sameFamily packet.source packet.destination ∧ 8 ≤ h.length ∧
      h.length ≤ packet.bytes.length ∧ checksumValid packet h then
    some h
  else none

structure Send where
  source : List Nat
  destination : List Nat
  sourcePort : Nat
  destinationPort : Nat
  payload : List Nat
  deriving DecidableEq

inductive Command where
  | bind (port : Nat)
  | unbind (port : Nat)
  | send (s : Send)
  deriving DecidableEq

inductive Pending where
  | send (s : Send) (length : Nat)
  | unreachable (packet : Datagram)
  deriving DecidableEq

inductive Event where
  | bound (asked : Nat) (port : Option Nat)
  | received (source destination : List Nat) (h : Header) (payload : List Nat)
  deriving DecidableEq

inductive IpOutput where
  | send (source destination header payload : List Nat)
  | portUnreachable (original : Datagram)
  deriving DecidableEq

/-- RFC 6335 section 6: the dynamic, or ephemeral, ports. -/
def ephemeral (port : Nat) : Prop := 49152 ≤ port ∧ port ≤ 65535

structure State where
  ports : List Nat
  reportUnreachable : Bool
  received : Option (Header × Datagram)
  answer : Option (Nat × Option Nat)
  pending : Option Pending
  dropped : Nat
  deriving DecidableEq

def discard (s : State) : State :=
  { s with dropped := min (2^64 - 1) (s.dropped + 1) }

/-- Whether IP may give a datagram, and the application a command. -/
def ipRoom (s : State) : Bool := s.received.isNone
def userRoom (s : State) : Bool := s.pending.isNone && s.answer.isNone

def deliver (s : State) (packet : Datagram) (h : Header) : State :=
  if h.destination ∈ s.ports then { s with received := some (h, packet) }
  else if s.reportUnreachable && packet.replyAllowed && s.pending.isNone then
    { s with pending := some (.unreachable packet) }
  else discard s

def receive (s : State) (packet : Datagram) : State :=
  match decode packet with
  | none => discard s
  | some h => deliver s packet h

/-- Binding port 0 picks any free ephemeral port; which one is the engine's
    choice. Any other port is bound if it is free. -/
def BindAnswer (s : State) (asked : Nat) (port : Option Nat) : Prop :=
  if asked = 0 then
    (∀ p, port = some p → ephemeral p ∧ p ∉ s.ports) ∧
    (port = none → ∀ p, ephemeral p → p ∈ s.ports)
  else port = (if asked ∈ s.ports then none else some asked)

def bind (s : State) (asked : Nat) (port : Option Nat) : State :=
  { s with ports := port.toList ++ s.ports, answer := some (asked, port) }

def unbind (s : State) (port : Nat) : State :=
  { s with ports := s.ports.filter (· ≠ port) }

def send (s : State) (c : Send) : State :=
  if ¬sameFamily c.source c.destination ∨ c.payload.length + 8 > 65535 then discard s
  else { s with pending := some (.send c (c.payload.length + 8)) }

def octets (n : Nat) : List Nat := [n / 256 % 256, n % 256]

def sendHeader (c : Send) (length : Nat) : List Nat :=
  let checksum := 65535 - (words c.source + words c.destination + 17 + length +
    c.sourcePort + c.destinationPort + length + words c.payload) % 65535
  octets c.sourcePort ++ octets c.destinationPort ++ octets length ++ octets checksum

/-- A bind's answer comes before any received datagram. -/
def userOutput (s : State) : Option Event × State :=
  match s.answer with
  | some (asked, port) => (some (.bound asked port), { s with answer := none })
  | none =>
    match s.received with
    | some (h, p) =>
      (some (.received p.source p.destination h ((p.bytes.drop 8).take (h.length - 8))),
        { s with received := none })
    | none => (none, s)

def ipOutput (s : State) : Option IpOutput := do
  match ← s.pending with
  | .unreachable p => some (.portUnreachable p)
  | .send c length => some (.send c.source c.destination (sendHeader c length) c.payload)

inductive Action where
  | ipStep (input : Option Datagram)
  | userStep (input : Option Command)
  | drainUser
  | drainIp

inductive Observation where
  | stepped (progress consumed : Bool)
  | user (output : Option Event)
  | ip (output : Option IpOutput)

inductive Transition : State → Action → Observation → State → Prop where
  | ipEmpty (s : State) : Transition s (.ipStep none) (.stepped false false) s
  | ipFull (s : State) (p : Datagram) (full : ipRoom s = false) :
      Transition s (.ipStep (some p)) (.stepped false false) s
  | ipPacket (s : State) (p : Datagram) (room : ipRoom s = true) :
      Transition s (.ipStep (some p)) (.stepped true true) (receive s p)
  | userEmpty (s : State) : Transition s (.userStep none) (.stepped false false) s
  | userFull (s : State) (c : Command) (full : userRoom s = false) :
      Transition s (.userStep (some c)) (.stepped false false) s
  | userBind (s : State) (asked : Nat) (port : Option Nat) (room : userRoom s = true)
      (chosen : BindAnswer s asked port) :
      Transition s (.userStep (some (.bind asked))) (.stepped true true) (bind s asked port)
  | userUnbind (s : State) (port : Nat) (room : userRoom s = true) :
      Transition s (.userStep (some (.unbind port))) (.stepped true true) (unbind s port)
  | userSend (s : State) (c : Send) (room : userRoom s = true) :
      Transition s (.userStep (some (.send c))) (.stepped true true) (send s c)
  | drainUser (s : State) :
      Transition s .drainUser (.user (userOutput s).1) (userOutput s).2
  | drainIp (s : State) :
      Transition s .drainIp (.ip (ipOutput s)) { s with pending := none }

/-- An unbound valid packet requests its original error if permitted and room exists. -/
theorem unbound_unreachable (s : State) (p : Datagram) (h : Header)
    (valid : decode p = some h) (unbound : h.destination ∉ s.ports)
    (reports : s.reportUnreachable = true) (allowed : p.replyAllowed = true)
    (room : s.pending = none) :
    receive s p = { s with pending := some (.unreachable p) } := by
  simp [receive, valid, deliver, unbound, reports, allowed, room]

/-- Silent policy drops and counts the packet without changing either place. -/
theorem silent_control (s : State) (p : Datagram) (h : Header)
    (valid : decode p = some h) (unbound : h.destination ∉ s.ports)
    (silent : s.reportUnreachable = false) : receive s p = discard s := by
  simp [receive, valid, deliver, unbound, silent]

/-- An IP prohibition drops and counts the packet without requesting an error. -/
theorem prohibited_reply (s : State) (p : Datagram) (h : Header)
    (valid : decode p = some h) (unbound : h.destination ∉ s.ports)
    (prohibited : p.replyAllowed = false) : receive s p = discard s := by
  simp [receive, valid, deliver, unbound, prohibited]

/-- Invalid wire data is dropped and counted. -/
theorem invalid_discard (s : State) (p : Datagram) (invalid : decode p = none) :
    receive s p = discard s := by simp [receive, invalid]

/-- A valid packet to a bound port is held for the application. -/
theorem bound_delivery (s : State) (p : Datagram) (h : Header)
    (valid : decode p = some h) (bound : h.destination ∈ s.ports) :
    receive s p = { s with received := some (h, p) } := by
  simp [receive, valid, deliver, bound]

/-- A held datagram is never overwritten: IP's input waits until it is taken. -/
theorem held_datagram_waits (s : State) (p : Datagram) (s' : State) (o : Observation)
    (full : s.received.isSome = true) (t : Transition s (.ipStep (some p)) o s') :
    s' = s := by
  cases t <;> first
    | rfl
    | (cases h : s.received <;> simp_all [ipRoom])

/-- A held send or error is never overwritten: commands wait until IP takes it. -/
theorem held_send_waits (s : State) (c : Command) (s' : State) (o : Observation)
    (full : s.pending.isSome = true) (t : Transition s (.userStep (some c)) o s') :
    s' = s := by
  cases t <;> first
    | rfl
    | (cases h : s.pending <;> simp_all [userRoom])

/-- A port already bound is not bound again. -/
theorem bound_port_refused (s : State) (asked : Nat) (port : Option Nat)
    (named : asked ≠ 0) (taken : asked ∈ s.ports) (chosen : BindAnswer s asked port) :
    port = none := by
  simp_all [BindAnswer]

/-- An oversize user datagram is dropped and counted. -/
theorem oversize_send (s : State) (c : Send) (large : c.payload.length + 8 > 65535) :
    send s c = discard s := by simp [send, large]

/-- A send across address families is dropped and counted. -/
theorem mixed_send (s : State) (c : Send) (mixed : sameFamily c.source c.destination = false) :
    send s c = discard s := by simp [send, mixed]

/-- A legal send is retained until IP pulls it. -/
theorem accepted_send (s : State) (c : Send)
    (family : sameFamily c.source c.destination = true)
    (fits : c.payload.length + 8 ≤ 65535) :
    send s c = { s with pending := some (.send c (c.payload.length + 8)) } := by
  simp [send, family, Nat.not_lt.mpr fits]

/-- A zero checksum is refused over IPv6. -/
theorem ipv6_zero_checksum (p : Datagram) (h : Header) (v6 : ipv4 p.source = false)
    (zero : h.checksum = 0) : ¬checksumValid p h := by
  simp [checksumValid, v6, zero]

end UdpSpec
