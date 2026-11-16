import Aeneas

namespace UdpSpec

/- RFC 768 and RFC 8200 section 8.1. IP supplies reassembled datagrams
and permission to issue ICMP errors. Each bound port retains unread datagrams
within its receive byte budget. Full ports drop and count. Commands, reports
and received datagrams have independent obligations. -/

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
  deriving DecidableEq

inductive Event where
  | bound (asked : Nat) (port : Option Nat)
  | received (source destination : List Nat) (h : Header) (payload : List Nat)
  deriving DecidableEq

inductive IpOutput where
  | send (source destination header payload : List Nat)
  | portUnreachable (original : Datagram)
  deriving DecidableEq

def ephemeral (port : Nat) : Prop := 49152 ≤ port ∧ port ≤ 65535

structure Port where
  number : Nat
  received : List (Header × Datagram) := []
  dropped : Nat := 0
  deriving DecidableEq

def used (p : Port) : Nat := (p.received.map (fun item => item.1.length)).sum

structure State where
  ports : List Port
  receiveBuffer : Nat
  reportUnreachable : Bool
  answer : Option (Nat × Option Nat)
  pending : Option Pending
  report : Option Datagram
  dropped : Nat
  deriving DecidableEq

def discard (s : State) : State :=
  { s with dropped := min (2^64 - 1) (s.dropped + 1) }

def ipRoom (_s : State) : Bool := true
def userRoom (s : State) : Bool := s.pending.isNone && s.answer.isNone

def port (s : State) (number : Nat) : Option Port :=
  s.ports.find? (fun row => row.number == number)

def put (s : State) (p : Port) : State :=
  { s with ports := s.ports.map (fun row => if row.number = p.number then p else row) }

/-- Receive capacity counts the UDP header as well as its payload, so
empty datagrams also consume room. -/
abbrev full (s : State) (p : Port) (h : Header) : Prop :=
  s.receiveBuffer < used p + h.length

def deliver (s : State) (packet : Datagram) (h : Header) : State :=
  match port s h.destination with
  | some row =>
    if full s row h then
      discard (put s { row with dropped := min (2^64 - 1) (row.dropped + 1) })
    else put s { row with received := row.received ++ [(h, packet)] }
  | none =>
    if s.reportUnreachable && packet.replyAllowed && s.report.isNone then
      { s with report := some packet }
    else discard s

def receive (s : State) (packet : Datagram) : State :=
  match decode packet with
  | none => discard s
  | some h => deliver s packet h

def BindAnswer (s : State) (asked : Nat) (answer : Option Nat) : Prop :=
  if asked = 0 then
    (∀ p, answer = some p → ephemeral p ∧ port s p = none) ∧
    (answer = none → ∀ p, ephemeral p → (port s p).isSome)
  else answer = if (port s asked).isSome then none else some asked

def bind (s : State) (asked : Nat) (answer : Option Nat) : State :=
  let fresh : List Port := answer.toList.map (fun number => ⟨number, [], 0⟩)
  { s with ports := fresh ++ s.ports, answer := some (asked, answer) }

def unbind (s : State) (number : Nat) : State :=
  { s with ports := s.ports.filter (fun p => p.number != number) }

def send (s : State) (c : Send) : State :=
  if ¬sameFamily c.source c.destination ∨ c.payload.length + 8 > 65535 then discard s
  else { s with pending := some (.send c (c.payload.length + 8)) }

def octets (n : Nat) : List Nat := [n / 256 % 256, n % 256]

def sendHeader (c : Send) (length : Nat) : List Nat :=
  let checksum := 65535 - (words c.source + words c.destination + 17 + length +
    c.sourcePort + c.destinationPort + length + words c.payload) % 65535
  octets c.sourcePort ++ octets c.destinationPort ++ octets length ++ octets checksum

/-- Ports may be polled in any order; each port delivers in arrival order. -/
def userOutput (s : State) (number : Nat) : Option Event × State :=
  match s.answer with
  | some (asked, answer) => (some (.bound asked answer), { s with answer := none })
  | none =>
    match port s number with
    | some row =>
      match row.received with
      | (h, p) :: rest =>
        (some (.received p.source p.destination h ((p.bytes.drop 8).take (h.length - 8))),
          put s { row with received := rest })
      | [] => (none, s)
    | none => (none, s)

def ipOutput (s : State) : Option IpOutput × State :=
  match s.pending with
  | some (.send c length) =>
      (some (.send c.source c.destination (sendHeader c length) c.payload),
        { s with pending := none })
  | none =>
    (s.report.map IpOutput.portUnreachable, { s with report := none })

inductive Action where
  | ipStep (input : Option Datagram)
  | userStep (input : Option Command)
  | drainUser (number : Nat)
  | drainIp

inductive Observation where
  | stepped (progress consumed : Bool)
  | user (output : Option Event)
  | ip (output : Option IpOutput)

inductive Transition : State → Action → Observation → State → Prop where
  | ipEmpty (s : State) : Transition s (.ipStep none) (.stepped false false) s
  | ipPacket (s : State) (p : Datagram) :
      Transition s (.ipStep (some p)) (.stepped true true) (receive s p)
  | userEmpty (s : State) : Transition s (.userStep none) (.stepped false false) s
  | userFull (s : State) (c : Command) (h : userRoom s = false) :
      Transition s (.userStep (some c)) (.stepped false false) s
  | userBind (s : State) (asked : Nat) (answer : Option Nat)
      (room : userRoom s = true) (chosen : BindAnswer s asked answer) :
      Transition s (.userStep (some (.bind asked))) (.stepped true true) (bind s asked answer)
  | userUnbind (s : State) (number : Nat) (room : userRoom s = true) :
      Transition s (.userStep (some (.unbind number))) (.stepped true true) (unbind s number)
  | userSend (s : State) (c : Send) (room : userRoom s = true) :
      Transition s (.userStep (some (.send c))) (.stepped true true) (send s c)
  | drainUser (s : State) (number : Nat) :
      Transition s (.drainUser number) (.user (userOutput s number).1) (userOutput s number).2
  | drainIp (s : State) :
      Transition s .drainIp (.ip (ipOutput s).1) (ipOutput s).2

theorem network_preserves_command_room (s : State) (p : Datagram) :
    userRoom (receive s p) = userRoom s := by
  simp only [receive]
  split
  · rfl
  · simp only [deliver]
    split
    · split <;> rfl
    · split <;> rfl

theorem full_port_drops_and_counts (s : State) (p : Datagram) (h : Header) (row : Port)
    (valid : decode p = some h) (bound : port s h.destination = some row)
    (blocked : full s row h) :
    receive s p =
      discard (put s { row with dropped := min (2^64 - 1) (row.dropped + 1) }) := by
  simp [receive, valid, deliver, bound, blocked]

theorem unbound_unreachable (s : State) (p : Datagram) (h : Header)
    (valid : decode p = some h) (unbound : port s h.destination = none)
    (reports : s.reportUnreachable = true) (allowed : p.replyAllowed = true)
    (room : s.report = none) :
    receive s p = { s with report := some p } := by
  simp [receive, valid, deliver, unbound, reports, allowed, room]

theorem invalid_discard (s : State) (p : Datagram) (invalid : decode p = none) :
    receive s p = discard s := by simp [receive, invalid]

theorem silent_control (s : State) (p : Datagram) (h : Header)
    (valid : decode p = some h) (unbound : port s h.destination = none)
    (silent : s.reportUnreachable = false) : receive s p = discard s := by
  simp [receive, valid, deliver, unbound, silent]

theorem prohibited_reply (s : State) (p : Datagram) (h : Header)
    (valid : decode p = some h) (unbound : port s h.destination = none)
    (prohibited : p.replyAllowed = false) : receive s p = discard s := by
  simp [receive, valid, deliver, unbound, prohibited]

theorem bound_delivery (s : State) (p : Datagram) (h : Header) (row : Port)
    (valid : decode p = some h) (bound : port s h.destination = some row)
    (room : ¬full s row h) :
    receive s p = put s { row with received := row.received ++ [(h, p)] } := by
  simp [receive, valid, deliver, bound, room]

theorem held_send_waits (s : State) (c : Command) (s' : State) (o : Observation)
    (full : s.pending.isSome = true) (t : Transition s (.userStep (some c)) o s') :
    s' = s := by
  cases t <;> first
    | rfl
    | (cases h : s.pending <;> simp_all [userRoom])

theorem bound_port_refused (s : State) (asked : Nat) (answer : Option Nat)
    (named : asked ≠ 0) (taken : (port s asked).isSome = true)
    (chosen : BindAnswer s asked answer) : answer = none := by
  simp_all [BindAnswer]

theorem oversize_send (s : State) (c : Send) (large : c.payload.length + 8 > 65535) :
    send s c = discard s := by simp [send, large]

theorem mixed_send (s : State) (c : Send) (mixed : sameFamily c.source c.destination = false) :
    send s c = discard s := by simp [send, mixed]

theorem accepted_send (s : State) (c : Send)
    (family : sameFamily c.source c.destination = true)
    (fits : c.payload.length + 8 ≤ 65535) :
    send s c = { s with pending := some (.send c (c.payload.length + 8)) } := by
  simp [send, family, Nat.not_lt.mpr fits]

theorem ipv6_zero_checksum (p : Datagram) (h : Header) (v6 : ipv4 p.source = false)
    (zero : h.checksum = 0) : ¬checksumValid p h := by
  simp [checksumValid, v6, zero]

end UdpSpec
