import Aeneas

namespace UdpSpec

/- IP supplies reassembled IPv4 datagrams and permission to issue ICMP errors.
UDP validates the wire header, dispatches bound ports, and sends user datagrams.
Each neighbor has one pending datagram. Full places drop and count; neither
neighbor blocks input pulls. There are no timers or application decisions. -/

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

def checksumValid (packet : Datagram) (h : Header) : Prop :=
  h.checksum = 0 ∨
    (words packet.source + words packet.destination + 17 + h.length +
      words (packet.bytes.take h.length)) % 65535 = 0

instance (packet : Datagram) (h : Header) : Decidable (checksumValid packet h) :=
  inferInstanceAs (Decidable (_ ∨ _))

def decode (packet : Datagram) : Option Header := do
  let h ← header packet.bytes
  if 8 ≤ h.length ∧ h.length ≤ packet.bytes.length ∧ checksumValid packet h then
    some h
  else none

structure Command where
  source : List Nat
  destination : List Nat
  sourcePort : Nat
  destinationPort : Nat
  payload : List Nat
  deriving DecidableEq

inductive Pending where
  | send (command : Command) (length : Nat)
  | unreachable (packet : Datagram)
  deriving DecidableEq

inductive Event where
  | received (source destination : List Nat) (h : Header) (payload : List Nat)
  deriving DecidableEq

inductive IpOutput where
  | send (source destination header payload : List Nat)
  | portUnreachable (original : Datagram)
  deriving DecidableEq

structure State where
  ports : List Nat
  reportUnreachable : Bool
  received : Option (Header × Datagram)
  pending : Option Pending
  dropped : Nat
  deriving DecidableEq

def discard (s : State) : State :=
  { s with dropped := min (2^64 - 1) (s.dropped + 1) }

def deliver (s : State) (packet : Datagram) (h : Header) : State :=
  if h.destination ∈ s.ports then
    if s.received.isNone then { s with received := some (h, packet) } else discard s
  else if s.reportUnreachable && packet.replyAllowed && s.pending.isNone then
    { s with pending := some (.unreachable packet) }
  else discard s

def receive (s : State) (packet : Datagram) : State :=
  match decode packet with
  | none => discard s
  | some h => deliver s packet h

def send (s : State) (command : Command) : State :=
  if s.pending.isSome ∨ command.payload.length + 8 > 65535 then discard s
  else { s with pending := some (.send command (command.payload.length + 8)) }

def octets (n : Nat) : List Nat := [n / 256 % 256, n % 256]

def sendHeader (c : Command) (length : Nat) : List Nat :=
  let checksum := 65535 - (words c.source + words c.destination + 17 + length +
    c.sourcePort + c.destinationPort + length + words c.payload) % 65535
  octets c.sourcePort ++ octets c.destinationPort ++ octets length ++ octets checksum

def userOutput (s : State) : Option Event := do
  let (h, p) ← s.received
  some (.received p.source p.destination h ((p.bytes.drop 8).take (h.length - 8)))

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
  | ipPacket (s : State) (p : Datagram) :
      Transition s (.ipStep (some p)) (.stepped true true) (receive s p)
  | userEmpty (s : State) : Transition s (.userStep none) (.stepped false false) s
  | userCommand (s : State) (c : Command) :
      Transition s (.userStep (some c)) (.stepped true true) (send s c)
  | drainUser (s : State) :
      Transition s .drainUser (.user (userOutput s)) { s with received := none }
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

/-- A full receive place preserves its former packet and counts the arriving loss. -/
theorem full_receive (s : State) (p : Datagram) (h : Header)
    (valid : decode p = some h) (bound : h.destination ∈ s.ports)
    (full : s.received.isSome = true) : receive s p = discard s := by
  cases slot : s.received <;> simp_all [receive, deliver]

/-- Sending into a full IP place preserves its former packet and counts the loss. -/
theorem full_send (s : State) (c : Command) (full : s.pending.isSome = true) :
    send s c = discard s := by simp [send, full]

/-- An oversize user datagram is dropped and counted. -/
theorem oversize_send (s : State) (c : Command) (large : c.payload.length + 8 > 65535) :
    send s c = discard s := by simp [send, large]

/-- A legal send in an empty place is retained until IP pulls it. -/
theorem accepted_send (s : State) (c : Command) (room : s.pending = none)
    (fits : c.payload.length + 8 ≤ 65535) :
    send s c = { s with pending := some (.send c (c.payload.length + 8)) } := by
  simp [send, room, Nat.not_lt.mpr fits]

end UdpSpec
