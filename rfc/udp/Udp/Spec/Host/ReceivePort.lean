import Udp.Spec.Host.Address

namespace Udp.Host

/-! ## The receive ports (RFC 768 User Interface, Fields) -/

/-- RFC 768 User Interface: "A user interface should allow the creation of
new receive ports". RFC 768 Fields: "Destination Port has a meaning within
the context of a particular internet destination address." A receive port
names its port within one local address, or within every local address
(`address = none`): RFC 1122 4.1.5 lists "Applic layer can specify Local IP
addr" and "Applic layer specify wild Local IP addr" as MUSTs of 4.1.3.5.

A receive port may also name the one remote address and port it takes
datagrams from (`remote`), when the application asks the host to filter.
"Many operating systems also allow a UDP socket to be connected, i.e., to bind
a UDP socket to a specific pair of addresses and ports. This is similar to the
corresponding TCP sockets API functionality. However, for UDP, this is only a
local operation that serves to simplify the local send/receive functions and
to filter the traffic for the specified addresses and ports." (RFC 8085 5).
RFC 8085 5.1: "Applications SHOULD implement receiver port and address checks
at the application layer or explicitly request that the operating system
filter the received packets to prevent receiving packets with an arbitrary
port." -/
structure ReceivePort where
  address : Option Address
  port : Nat
  remote : Option (Address × Nat)
  deriving DecidableEq

/-- The datagram comes from the receive port's remote address and port, or
the receive port names none. -/
def ReceivePort.FromRemote (p : ReceivePort) (d : Delivered) : Prop :=
  match p.remote with
  | none => True
  | some (ra, rp) => ra.octets = d.addrs.src ∧ d.srcPort = some rp

/-- The receive port takes datagram `d`: its port is the Destination Port,
in the context of the datagram's destination. For a datagram to a broadcast
or multicast address that context is the specific destination (RFC 1122
3.2.1.3: "For most purposes, a datagram addressed to a broadcast or
multicast destination is processed as if it had been addressed to one of
the host's IP addresses; we use the term "specific-destination address" for
the equivalent local IP address of the host"). A datagram with no specific
destination (its arrival interface has no address, `Udp.SpecificDestinationValid`)
has no local address for its context, so only a receive port of every local
address takes it. A receive port that names a remote takes only what comes
from it (`FromRemote`). -/
def ReceivePort.Receives (p : ReceivePort) (d : Delivered) : Prop :=
  p.port = d.dstPort ∧ (p.address = none ∨ p.address.map Address.octets = d.specificDestination) ∧
    p.FromRemote d

end Udp.Host
