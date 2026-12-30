import Dns.Facts.ProtoSpec
import DnsEngine.Top.Resolver.Run

/-! # What each query of a resolver keeps

`SentOk host before route s`: the query `s`, which the resolver sent on `route` after
the events `before`, keeps every rule `rfc/dns` has for a query by itself. -/

set_option autoImplicit false

open Dns

namespace DnsResolver

/-- The host a resolver runs on: the source ports it excludes (RFC 5452 9.2,
`PortExclusionsUnavailable`), its own IP addresses (RFC 1122 3.2.1.3), and
the largest UDP payload it can receive (RFC 6891 6.2.3,
`PayloadAdvertisementRecommended`). -/
structure Host where
  excluded : List (Fin (2 ^ 16))
  addresses : List Bytes
  receivable : Nat

/-- The transport of a query on this way. -/
def Route.transport : Route → Transport
  | .udp _ _ => .udp
  | .tcp _ => .tcp 0

/- RFC text (verbatim):
RFC 5452 9.2:
  o  Use an unpredictable query ID for outgoing queries, utilizing the
     full range available (0-65535).

RFC 5452 9.2:
  o  Use an unpredictable source port for outgoing queries from the
     range of available ports (53, or 1024 and above) that is as large
     as possible and practicable;

RFC 5452 9.2:
  Resolver implementations SHOULD provide means to avoid usage of
  certain ports.

RFC 791 3.1:
  Source Address:  32 bits

RFC 8200 3:
  Source Address      128-bit address of the originator of the
                      packet.  See [RFC4291].

RFC 1122 3.2.1.3:
  When a host sends any datagram, the IP source address MUST
  be one of its own IP addresses (but not a broadcast or multicast
  address).

RFC 1035 4.2.1:
  UDP is not acceptable for zone transfers, but is the recommended method
  for standard queries in the Internet.

RFC 6891 6.2.3:
  The requestor SHOULD place a value in this field that it can actually
  receive.
-/
/-- What one query keeps, given the events `before` it.
* RFC 5452 9.2: its ID, and over UDP its source port, are a draw of the
  entropy source made before it (the resolver chooses neither, so both are
  as unpredictable as the source); the source port is in `QueryPortRange`
  and not excluded, and the source address has the server's family
  (`Endpoint.SameFamily`, RFC 791 3.1, RFC 8200 3) and is one of the host's
  own addresses (RFC 1122 3.2.1.3).
* RFC 1035 2.3.4 and 3.1: the question name is a valid domain name `n`, and
  the query is the standard query for that question
  (`DnsQueryWire.queryMessage`), which a stack may send
  (`QuerySenderRules`, RFC 1035 4.1.1), whose uncompressed octets `Encodes`
  it and fit a UDP request (`UdpRequestFits none`, RFC 1035 4.2.1), which is
  no zone transfer over UDP (`AxfrQueryTransportOk`, RFC 1035 4.2.1), and
  whose OPT offers no more than the host can receive
  (`PayloadAdvertisementRecommended`, RFC 6891 6.2.3). -/
def SentOk (host : Host) (before : List Event) (route : Route) (s : Sent) : Prop :=
  (∃ port, Event.draw s.id port ∈ before ∧
    ∀ src dst, route = .udp src dst → src.port.val = port.val) ∧
  (∀ src dst, route = .udp src dst →
    QueryPortRange src.port ∧ src.port ∉ host.excluded ∧ Endpoint.SameFamily src dst ∧
      src.addr ∈ host.addresses) ∧
  ∃ n, Name.Valid n ∧ s.qname = Name.flat n ∧
    let query := DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload
    QuerySenderRules query ∧ Encodes query (Encode.message query) ∧
    UdpRequestFits none (Encode.message query) ∧ AxfrQueryTransportOk query route.transport ∧
    ∀ o, query.opt? = some o → PayloadAdvertisementRecommended host.receivable o

/-- Every query of the run keeps `SentOk`. -/
def SendsOk (host : Host) (run : List Event) : Prop :=
  ∀ i h route s, run[i]? = some (.sent h route s) → SentOk host (run.take i) route s

end DnsResolver
