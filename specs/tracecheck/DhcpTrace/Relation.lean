module

public import DhcpProtoSpec

/-! Sender and wire requirements observable on a direct Ethernet link.
The scenario binds each response to the immediately preceding request and
each subsequent client action to earlier datagrams in the same lease.
Server policy and timers inside endpoints are external to the capture. -/

@[expose] public section

namespace DhcpTrace
open Dhcp

structure Datagram where
  wire : Bytes
  destination : Dest

structure Link where
  clientMac : Bytes
  serverIp : IPv4

def WireConforms (d : Datagram) : Prop :=
  (∃ m, Dhcp.Conforms d.wire m) ∧ DatagramSizeOk d.wire d.destination

def FromClient (link : Link) (send : ClientSend) (d : Datagram) : Prop :=
  let known := match send with
    | .discover _ | .requestInitReboot _ => none
    | _ => some link.serverIp
  match decode d.wire with
  | .ok rd =>
    ClientSendMust 1 link.clientMac send rd.msg ∧
    ClientDestOk send known d.destination
  | .error _ => False

/-- The controlled link supports link-layer unicast to the client. -/
def FromServer (link : Link) (send : ServerSend) (d : Datagram) : Prop :=
  match decode d.wire with
  | .ok rd =>
    ServerSendMust (· = link.serverIp) send rd.msg ∧ ServerTimesMust rd.msg ∧
    ServerBytesMust send d.wire ∧ ReplyDestOk (fun _ _ => true) send rd.msg d.destination
  | .error _ => False

structure LeaseCapture where
  discover : Datagram
  offer : Datagram
  selecting : Datagram
  ack : Datagram
  renewal : Datagram
  renewed : Datagram
  release : Datagram

def LeaseCapture.datagrams (c : LeaseCapture) : List Datagram :=
  [c.discover, c.offer, c.selecting, c.ack, c.renewal, c.renewed, c.release]

def clientMessages (datagrams : List Datagram) : List Message :=
  datagrams.filterMap fun d => match decode d.wire with
    | .ok rd => some rd.msg
    | .error _ => none

def WithMessage (d : Datagram) (P : Message → Prop) : Prop :=
  match decode d.wire with
  | .ok rd => P rd.msg
  | .error _ => False

def LeaseExchange (link : Link) (c : LeaseCapture) : Prop :=
  FromClient link (.discover c.discover.destination.dstIp) c.discover ∧
  (WithMessage c.discover fun disc => FromServer link (.offer disc) c.offer) ∧
  (WithMessage c.discover fun disc => WithMessage c.offer fun off =>
    FromClient link
      (.requestSelecting off disc.secs c.discover.destination.dstIp false) c.selecting) ∧
  (WithMessage c.selecting fun sel => FromServer link (.ackRequest sel) c.ack) ∧
  (WithMessage c.ack fun ack => FromClient link (.requestRenewing ack.yiaddr link.serverIp) c.renewal) ∧
  (WithMessage c.renewal fun renew => FromServer link (.ackRequest renew) c.renewed) ∧
  (WithMessage c.renewed fun renewed => FromClient link (.release renewed.yiaddr link.serverIp) c.release)

def LeaseConforms (link : Link) (c : LeaseCapture) : Prop :=
  (∀ d ∈ c.datagrams, WireConforms d) ∧
  ClientSessionMust (clientMessages [c.discover, c.selecting, c.renewal, c.release]) ∧
  LeaseExchange link c

def NakConforms (link : Link) (cached : IPv4) (request nak : Datagram) : Prop :=
  WireConforms request ∧ WireConforms nak ∧
  FromClient link (.requestInitReboot cached) request ∧
  (WithMessage request fun req => FromServer link (.nak req) nak)

end DhcpTrace
