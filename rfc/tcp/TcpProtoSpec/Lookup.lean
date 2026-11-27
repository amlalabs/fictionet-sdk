import TcpProtoSpec
import AddressesRoutes

/-!
# Which record an arriving segment reaches (RFC 9293 §§3.4.1, 3.9.1.1, 3.10.7)

A host keeps connection records. A connection is named by its pair of
sockets; a record in LISTEN by what its passive OPEN asked for: a local
port, a local address or none, and a remote socket or none. `Dispatch` says
what may happen to a segment that arrives for the pair `pair`, given the
records the host holds (`Records`):

* segments to a broadcast or multicast destination and SYNs from an
  invalid source may be dropped before any record sees them;
* it is processed by the TCB of its pair, when that TCB exists, and by no
  other record;
* else by a record in LISTEN that awaits it;
* else in CLOSED, answered as `ClosedOk` says.

RFC 9293 leaves open which record takes a segment when several in LISTEN
await it; any of them is allowed.

The rules that follow inside the record (`ListenOk` in LISTEN, the
connection's log rules after it) are stated elsewhere in `rfc/tcp`.
-/

/- RFC 9293 §3.4.1, verbatim:

     A connection is defined by a pair of sockets.
-/

/- RFC 9293 §3.9.1.1, verbatim:

     A local connection name will be returned to the user by the TCP
     implementation.  The local connection name can then be used as a
     shorthand term for the connection defined by the <local socket,
     remote socket> pair.
-/

/- RFC 9293 §3.3.1, verbatim:

     Before we can discuss the operation of the TCP implementation in
     detail, we need to introduce some detailed terminology.  The
     maintenance of a TCP connection requires maintaining state for
     several variables.  We conceive of these variables being stored in a
     connection record called a Transmission Control Block or TCB.  Among
     the variables stored in the TCB are the local and remote IP addresses
     and port numbers, the IP security level, and compartment of the
     connection (see Appendix A.1), pointers to the user's send and
     receive buffers, pointers to the retransmit queue and to the current
     segment.  In addition, several variables relating to the send and
     receive sequence numbers are stored in the TCB.
-/

/- RFC 9293 §4 (Glossary), verbatim:

     connection
             A logical communication path identified by a pair of sockets.

     socket (or socket number, or socket address, or socket identifier)
             An address that specifically includes a port identifier, that
             is, the concatenation of an Internet Address with a TCP port.
-/

/- RFC 793 §1.5, verbatim:

     To allow for many processes within a single Host to use TCP
     communication facilities simultaneously, the TCP provides a set of
     addresses or ports within each host.  Concatenated with the network
     and host addresses from the internet communication layer, this forms
     a socket.  A pair of sockets uniquely identifies each connection.
     That is, a socket may be simultaneously used in multiple
     connections.
-/

/- RFC 9293 §3.9.1.1, verbatim:

     If the active/passive flag is set to passive, then this is a call to
     LISTEN for an incoming connection.  A passive OPEN may have either a
     fully specified remote socket to wait for a particular connection or
     an unspecified remote socket to wait for any call.
     [...]
     A passive OPEN call with a specified "local IP address" parameter
     will await an incoming connection request to that address.  If the
     parameter is unspecified, a passive OPEN will await an incoming
     connection request to any local IP address and then bind the local IP
     address of the connection to the particular address that is used.
-/

/- RFC 9293 §3.9.2.3, verbatim:

     RFC 1122 requires addresses to be validated in incoming SYN packets:

     |  An incoming SYN with an invalid source address MUST be ignored
     |  either by TCP or by the IP layer [(MUST-63)] (see
     |  Section 3.2.1.3).
     |
     |  A TCP implementation MUST silently discard an incoming SYN segment
     |  that is addressed to a broadcast or multicast address [(MUST-57)].
-/

/- RFC 9293 §3.10.7.1, verbatim:

     If the state is CLOSED (i.e., TCB does not exist), then
-/

namespace TcpProtoSpec

/-- IPv4 sources in this network and the IPv6 unspecified address cannot
identify a TCP peer. IPv4 may use such a source while learning its address. -/
def unspecifiedSource : AddressesRoutes.Address → Bool
  | .v4 a => AddressesRoutes.thisNetwork4 a
  | .v6 a => a == 0

namespace Lookup

variable {A : Type}

/-- RFC 9293 §4: a socket, "the concatenation of an Internet Address with a TCP port". -/
structure Socket (A : Type) where
  address : A
  port : UInt16
  deriving DecidableEq

/-- RFC 9293 §3.4.1: "A connection is defined by a pair of sockets." -/
structure Pair (A : Type) where
  localSocket : Socket A
  remoteSocket : Socket A
  deriving DecidableEq

/-- RFC 9293 §3.9.1.1: what a passive OPEN awaits: its local port, and a
local address and a remote socket, each specified or not. -/
structure Awaits (A : Type) where
  address : Option A
  port : UInt16
  remote : Option (Socket A)
  deriving DecidableEq

/-- RFC 9293 §3.9.1.1: a record in LISTEN awaits a connection request on
`pair`: to its local port, to its local address when one was specified,
and from its remote socket when one was specified. -/
def Awaits.takes (l : Awaits A) (pair : Pair A) : Prop :=
  l.port = pair.localSocket.port ∧
  (∀ a, l.address = some a → a = pair.localSocket.address) ∧
  (∀ s, l.remote = some s → s = pair.remoteSocket)

instance [DecidableEq A] (l : Awaits A) (pair : Pair A) : Decidable (l.takes pair) := by
  unfold Awaits.takes
  cases l.address <;> cases l.remote <;> simp <;> infer_instance

/-- The records a host holds, as the arrival rules see them: the pairs of
its TCBs past LISTEN, and what each of its records in LISTEN awaits. -/
structure Records (A : Type) where
  tcbs : List (Pair A)
  listening : List (Awaits A)

/-- Where an arriving segment went. -/
inductive Went (A : Type) where
  /-- Silently discarded before delivery to a record. -/
  | ignored
  /-- To the TCB of its pair. -/
  | tcb (pair : Pair A)
  /-- To a record in LISTEN that awaited it. -/
  | listen (l : Awaits A)
  /-- Processed in CLOSED, with this reply. -/
  | closed (reply : Option Segment)

/-- The destination rule applies to every segment. The separate source rule
applies to incoming SYNs. -/
def discardsIngress (e : Arrival) : Bool := discardsBroadcast e || discardsSyn e

/-- RFC 9293 §§3.4.1, 3.9.1.1, 3.9.2.3 and 3.10.7, and RFC 1122 §4.2.5.
A segment discarded at ingress never reaches a TCB or LISTEN record.
Admitted segments go to their TCB when one exists, or to a listener that
awaits their pair. With neither record, the CLOSED rule describes the reply. -/
def Dispatch (r : Records A) (pair : Pair A) (e : TcpProtoSpec.Arrival) : Went A → Prop
  | .ignored => discardsIngress e = true
  | .tcb p => discardsIngress e = false ∧ p = pair ∧ pair ∈ r.tcbs
  | .listen l => discardsIngress e = false ∧ pair ∉ r.tcbs ∧ l ∈ r.listening ∧ l.takes pair
  | .closed reply =>
      pair ∉ r.tcbs ∧ (∀ l ∈ r.listening, ¬ l.takes pair) ∧ ClosedOk e reply

theorem dispatch_discard_group (r : Records A) (pair : Pair A) (e : Arrival)
    (group : discardsBroadcast e = true) : Dispatch r pair e .ignored := by
  simp [Dispatch, discardsIngress, group]

/-- An admitted segment goes to its matching connection, or to an awaiting
listener if there is no matching connection. -/
theorem dispatch_cases (r : Records A) (pair : Pair A) (e : TcpProtoSpec.Arrival)
    (w : Went A) (h : Dispatch r pair e w) (kept : discardsIngress e = false) :
    (pair ∈ r.tcbs → w = .tcb pair) ∧
    (pair ∉ r.tcbs → (∃ l ∈ r.listening, l.takes pair) → ∃ l, w = .listen l) := by
  cases w with
  | ignored => exact absurd (show discardsIngress e = true from h) (by rw [kept]; decide)
  | tcb p => exact ⟨fun _ => by rw [h.2.1], fun hn _ => absurd (h.2.1 ▸ h.2.2) hn⟩
  | listen l => exact ⟨fun hp => absurd hp h.2.1, fun _ _ => ⟨l, rfl⟩⟩
  | closed reply =>
      refine ⟨fun hp => absurd hp h.1, fun _ ⟨l, hl, ht⟩ => absurd ht (h.2.1 l hl)⟩

end Lookup

end TcpProtoSpec
