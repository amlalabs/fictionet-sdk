import Udp.Spec.EphemeralSpec
import Udp.Spec.Host.ReceivePort

namespace Udp.Host

/-! ## Creating receive ports (RFC 768 User Interface, RFC 6056, RFC 8085 5.1) -/

/-- An application's request to create a receive port: the port, within one
local address or within every local address (`address = none`).

RFC 768 User Interface: "A user interface should allow the creation of new
receive ports".

RFC 1122 4.1.5, the MUSTs of section 4.1.3.5: "Applic layer can specify Local
IP addr" and "Applic layer specify wild Local IP addr". `remote`: the remote
address and port to filter on, if the application asks for that
(`ReceivePort`, RFC 8085 5).

`port = 0` names no port: RFC 6056 3.5's "bind(s, IP_address, port = *)",
for which "In some BSD-derived systems, the call to bind() will result in the
selection of an ephemeral port number." (RFC 6056 3.5). Zero is the value
RFC 768 gives a port field that is not used (RFC 768 Fields: "If not used,
a value of zero is inserted"). -/
structure BindRequest where
  address : Option Address
  port : Nat
  remote : Option (Address × Nat) := none

/-- The receive port a request asks for. -/
def BindRequest.receivePort (req : BindRequest) : ReceivePort := ⟨req.address, req.port, req.remote⟩

/-- The receive port a request asks for, on port `port`. -/
def BindRequest.withPort (req : BindRequest) (port : Nat) : ReceivePort :=
  ⟨req.address, port, req.remote⟩

/-- Why UDP may refuse to create a receive port. No RFC gives another reason.
* `portRange`: the port does not fit the 16-bit Destination Port field (RFC
  768 Format).
* `portZero`: RFC 8085 5.1: "A UDP receiver SHOULD NOT bind to port zero."
  The selection of an ephemeral port for a request that names none is what
  "some BSD-derived systems" do (RFC 6056 3.5), so a host need not select
  one.
* `notLocal`: the named address is not one of the host's: the application
  specifies a "Local IP addr" (RFC 1122 4.1.5).
* `familyMismatch`: the named local address and remote filter address are of
  different IP address families, so no IP datagram can match both (RFC 768;
  RFC 8200 8.1).
* `inUse`: a receive port already takes datagrams the requested one would
  take: the same port, an address both cover, and a remote both accept. UDP
  may refuse; no RFC requires the refusal, and when both are open a datagram
  goes to one receive port that takes it (`ArrivalAllowed`). No RFC sentence
  names this refusal; it is a reading of two.
  "Destination Port has a meaning within the context of a particular internet
  destination address." (RFC 768 Fields). RFC 7605 5, which RFC 8085 5.1
  gives for the use of UDP ports ("Recommendations for use of UDP ports are
  provided in [RFC7605]"): "The first purpose requires that each transport
  endpoint association (e.g., TCP connection or UDP pairwise association)
  using a given transport between a given pair of IP addresses use a
  different pair of port numbers". A second receive port that takes the
  datagrams of the same local address and port would give that port two
  meanings at one address.
* `noEphemeralPort`: the request names no port, and the selection of an
  ephemeral port ends in the pseudocode's "return ERROR" (RFC 6056 2.2,
  3.3; `Udp.Ephemeral.SelectsFor`).
* `tableFull`: the host has a configured receive-port table capacity
  (`maxPorts = some k`) and already holds at least `k` open receive ports. -/
inductive BindRefusal where
  | portRange
  | portZero
  | notLocal
  | familyMismatch
  | inUse
  | noEphemeralPort
  | tableFull
  deriving DecidableEq

/-- The result of a request to create a receive port: the port created, or a
refusal. -/
inductive BindOutcome where
  | bound (p : ReceivePort)
  | refused (r : BindRefusal)

/-- The IP address family a receive port constrains datagrams to, if any: its
local address's family when bound to a specific address, otherwise its remote
filter's family when connected, otherwise `none` (dual-stack wildcard). -/
def ReceivePort.family (p : ReceivePort) : Option Bool :=
  match p.address, p.remote with
  | some a, _ => some a.isV4
  | none, some (ra, _) => some ra.isV4
  | none, none => none

/-- Two receive ports overlap: the same port, an address both cover, a remote
both accept, and compatible IP address families (a socket bound to an IPv4
address and a wildcard-local socket connected to an IPv6 remote can never
match a common datagram). -/
def ReceivePort.Overlaps (p q : ReceivePort) : Prop :=
  p.port = q.port ∧ (p.address = none ∨ q.address = none ∨ p.address = q.address) ∧
    (p.remote = none ∨ q.remote = none ∨ p.remote = q.remote) ∧
    (p.family = none ∨ q.family = none ∨ p.family = q.family)

/-- The five-tuples of receive port `q` are unique among `ports`: no receive
port already takes a datagram `q` would take.

RFC 6056 2.2: "As each communication instance is identified by the
five-tuple {protocol, local IP address, local port, remote IP address,
remote port}, the selection of ephemeral port numbers must result in a
unique five-tuple." A receive port of every local address, or one that names
no remote, stands for each five-tuple it takes datagrams of; two receive
ports share a five-tuple exactly when they overlap. -/
def ReceivePort.Unique (ports : List ReceivePort) (q : ReceivePort) : Prop :=
  ∀ p ∈ ports, ¬ p.Overlaps q

/-- Port `port` is in use: a receive port has it. RFC 6056 2.2's
check_suitable_port "may, in addition, check that the port number is not in
use". -/
def ReceivePort.InUse (ports : List ReceivePort) (port : Nat) : Prop :=
  ∃ p ∈ ports, p.port = port

/-- The selection of an ephemeral port for request `req` (RFC 6056) gives
`result`: check_suitable_port reads the five-tuples of the receive port the
request would make on each port (`ReceivePort.Unique`) and the ports in use
(`ReceivePort.InUse`). When no remote endpoint is known (`req.remote = none`),
hash-based Algorithms 3 and 4 cannot compute `F(local_IP, remote_IP,
remote_port, secret_key)`.

"The remote IP address is the primary separator and must be included in the
offset calculation." (RFC 6056 3.3.3).
RFC 6056 3.5: "However, as neither the remote IP address nor the remote port
will be available to the ephemeral port selection function, the hash function
F() used in Algorithm 3 and Algorithm 4 will not have all the required
arguments, and thus the result of the hash function will be impossible to
compute." -/
def EphemeralSelects (f : Ephemeral.Facts) (d : Ephemeral.Draw) (ports : List ReceivePort)
    (req : BindRequest) (result : Option Nat) : Prop :=
  (req.remote = none → f.algorithm ≠ .hash ∧ f.algorithm ≠ .doubleHash) ∧
  Ephemeral.SelectsFor f d (fun port => ReceivePort.Unique ports (req.withPort port))
    (ReceivePort.InUse ports) result

/-- The refusal's rule applies to this request.
"Source Port is an optional field, when meaningful, it indicates the port of
the sending process, and may be assumed to be the port to which a reply
should be addressed in the absence of any other information.  If not used, a
value of zero is inserted." (RFC 768 Fields).
RFC 8085 5.1: "A UDP receiver SHOULD NOT bind to port zero." -/
def BindRefusalAllowed (hostAddresses : List Address) (ports : List ReceivePort)
    (f : Ephemeral.Facts) (d : Ephemeral.Draw) (req : BindRequest)
    (maxPorts : Option Nat := none) : BindRefusal → Prop
  | .portRange => 65536 ≤ req.port ∨ ∃ ra rp, req.remote = some (ra, rp) ∧ 65536 ≤ rp
  | .portZero => req.port = 0 ∨ ∃ ra, req.remote = some (ra, 0)
  | .notLocal => ∃ a, req.address = some a ∧ a ∉ hostAddresses
  | .familyMismatch => ∃ la ra rp, req.address = some la ∧ req.remote = some (ra, rp) ∧
      la.sameFamily ra = false
  | .inUse => ∃ q ∈ ports, q.Overlaps req.receivePort
  | .noEphemeralPort => req.port = 0 ∧ EphemeralSelects f d ports req none
  | .tableFull => ∃ k, maxPorts = some k ∧ k ≤ ports.length

/-- Every outcome the RFCs allow for a request to create a receive port: the
port the application named, within a local address of the host or every
address ("Applic layer can specify Local IP addr", "Applic layer specify wild
Local IP addr", RFC 1122 4.1.5), with any named remote port nonzero and in the
16-bit range (RFC 768 Format, Fields: port zero means unused Source Port, so
`ReceivePort.FromRemote` can never match a remote port of zero; RFC 8085 5.1)
and matching the local address family when both are named, and not already
present as an identical receive port (`p ∉ ports`); for a request that names no
port, the ephemeral port selected from the environment-supplied draw `d`
(RFC 6056 3.5: "the call to bind() will result in the selection of an ephemeral
port number"; `EphemeralSelects`); or a refusal with a reason
(`BindRefusalAllowed`). -/
def BindAllowed (hostAddresses : List Address) (ports : List ReceivePort) (f : Ephemeral.Facts)
    (d : Ephemeral.Draw) (req : BindRequest) (maxPorts : Option Nat := none) : BindOutcome → Prop
  | .bound p =>
      (∀ a, req.address = some a → a ∈ hostAddresses) ∧
      (∀ ra rp, req.remote = some (ra, rp) →
        1 ≤ rp ∧ rp < 65536 ∧ ∀ la, req.address = some la → la.sameFamily ra = true) ∧
      p ∉ ports ∧
      ((p = req.receivePort ∧ req.port < 65536) ∨
        (req.port = 0 ∧ ∃ port, p = req.withPort port ∧ EphemeralSelects f d ports req (some port)))
  | .refused r => BindRefusalAllowed hostAddresses ports f d req maxPorts r

/-- RFC 8085 5.1: "A UDP receiver SHOULD NOT bind to port zero." -/
def BindRecommended : BindOutcome → Prop
  | .bound p => p.port ≠ 0
  | .refused _ => True

end Udp.Host
