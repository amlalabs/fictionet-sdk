import Aeneas

namespace UdpSpec

/- RFC 768 defines the header, destination-port dispatch, and optional IPv4
checksum. RFC 1122 sections 4.1.3.1 and 4.1.3.4 require invalid checksums to
be discarded and recommend a port-unreachable error for an unbound port.
RFC 1122 section 3.2.2 prohibits some IP error replies. IP supplies that
permission, its retained IP header, and reassembled packets for this host.
The silent-drop switch is the engine's explicit policy alternative.

This is the receive-port machine. Its states are idle and pending output;
ports and policy are fixed when it is created. It has no timer transitions.
It does not specify an application send operation or an ICMP wire encoder.
-/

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

inductive Output where
  | received (source destination : List Nat) (h : Header) (payload : List Nat)
  | portUnreachable (original : Datagram)
  deriving DecidableEq

structure State where
  ports : List Nat
  reportUnreachable : Bool
  output : Option Output
  deriving DecidableEq

def deliver (ports : List Nat) (report : Bool) (packet : Datagram) (h : Header) :
    Option Output :=
  if h.destination ∈ ports then
    some (.received packet.source packet.destination h
      ((packet.bytes.drop 8).take (h.length - 8)))
  else if report && packet.replyAllowed then
    some (.portUnreachable packet)
  else none

def receive (state : State) (packet : Datagram) : Option Output := do
  let h ← decode packet
  deliver state.ports state.reportUnreachable packet h

inductive Action where
  | step (input : Option Datagram)
  | drain

inductive Observation where
  | stepped (progress : Bool) (consumed : Bool)
  | drained (output : Option Output)

/-- The allowed transitions. A pending output blocks every input pull;
an idle step pulls at most one packet, even when that packet is discarded.
A read empties the output slot and returns exactly its former contents. -/
inductive Transition : State → Action → Observation → State → Prop where
  | blocked (s : State) (output : Output) (input : Option Datagram)
      (pending : s.output = some output) :
      Transition s (.step input) (.stepped false false) s
  | empty (s : State) (idle : s.output = none) :
      Transition s (.step none) (.stepped false false) s
  | packet (s : State) (packet : Datagram) (idle : s.output = none) :
      Transition s (.step (some packet)) (.stepped true true)
        { s with output := receive s packet }
  | drain (s : State) :
      Transition s .drain (.drained s.output) { s with output := none }

/-- An unbound, valid datagram requests an error when both policies allow it. -/
theorem unbound_unreachable (s : State) (p : Datagram) (h : Header)
    (valid : decode p = some h) (unbound : h.destination ∉ s.ports)
    (reports : s.reportUnreachable = true) (allowed : p.replyAllowed = true) :
    receive s p = some (.portUnreachable p) := by
  simp [receive, valid, deliver, unbound, reports, allowed]

/-- The control discards valid datagrams to unbound ports without any output. -/
theorem silent_control (s : State) (p : Datagram) (h : Header)
    (valid : decode p = some h) (unbound : h.destination ∉ s.ports)
    (silent : s.reportUnreachable = false) : receive s p = none := by
  simp [receive, valid, deliver, unbound, silent]

/-- A prohibited IP error reply cannot become a port-unreachable request. -/
theorem prohibited_reply (s : State) (p : Datagram) (h : Header)
    (valid : decode p = some h) (unbound : h.destination ∉ s.ports)
    (prohibited : p.replyAllowed = false) : receive s p = none := by
  simp [receive, valid, deliver, unbound, prohibited]

/-- A malformed or corrupt packet produces no application data or error. -/
theorem invalid_discard (s : State) (p : Datagram) (invalid : decode p = none) :
    receive s p = none := by
  simp [receive, invalid]

end UdpSpec
