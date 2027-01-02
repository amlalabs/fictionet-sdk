import StackProofs.Acceptance.IpOptions
import UdpLayer.Top.Form.Retained
import UdpLayer.Top.Form.Pull

/-! # The datagrams a program sends

UDP's own form judges what UDP does with an ordinary datagram. A datagram also may wait: for the
interface to have an address, for the link address of a neighbour, or for the host to hold the
source it names; and it may go from 0.0.0.0 while the host acquires an address (RFC 1122
3.2.1.3 (a)). `UdpItem` is UDP's record with these beside the ordinary ones.

`DatagramsRead` ties every datagram that left, was refused or was reported to one the program
sent: the same ports and data (RFC 768), the destination and the options asked for ("An application MUST be able to specify
IP options to be sent in its UDP datagrams", RFC 1122 4.1.3.2), and the source
it named. RFC 1122 4.1.3.5: "An application program MUST be able to specify the IP source address
to be used for sending a UDP datagram or to leave it unspecified (in which case the networking
software will choose an appropriate source address)." -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open fictionet_interface_datagrams (IpSend Leading DfMode)

set_option autoImplicit false

namespace StackAccept

/-- A datagram UDP took, with the source it took for it. It waits in the queue of the socket `slot`. -/
structure UdpTaken where
  request : Udp.Host.SendRequest
  source : Option Udp.Host.Address
  slot : Usize

/-- One item at UDP's sides. A public send is asked for, and answered with what UDP took. -/
abbrev UdpEv := Ev Bl Ab layer.NoUnit Ur Rd Rf (Sum UdpPullCall Udp.Host.SendRequest) (Sum UdpPullAnswer UdpTaken) Nr

/-- What the program had heard without the answers to its public sends. -/
def ordinaryTold : Told Ab (Sum UdpPullAnswer UdpTaken) Nr → Option (Told Ab UdpPullAnswer Nr)
  | .record report => some (.record report)
  | .answer (.inl answer) => some (.answer answer)
  | .answer (.inr _) => none
  | .never why => some (.never why)

/-- The items as `rfc/udp` reads them: a public send is a SEND, and its answer is the datagram
taken, with its source and its socket. -/
def udpReading : Reading (Sum (Udp.Host.FromIp Msg) Udp.Host.ResolutionInput) (Sum (Udp.Host.Up Msg) UdpSaid)
    (Sum Udp.Host.Call UdpAsk) Udp.Host.ToIp (Took Bl Nr) (Told Ab (Sum UdpPullAnswer UdpTaken) Nr)
    (Asked layer.NoUnit Ur (Sum UdpPullCall Udp.Host.SendRequest)) (Item Rd Rf) where
  below := udpPullReading.below
  above past
    | .unit rq _ => nomatch rq
    | .request rq => nomatch rq
    | .call (.inl q) => udpPullReading.above (past.filterMap ordinaryTold) (.call q)
    | .call (.inr request) => .inl (.send request)
    | .refusal why => udpPullReading.above (past.filterMap ordinaryTold) (.refusal why)
  up heard model :=
    match heard with
    | .answer (.inr taken) => model = .inl (.taken taken.request taken.source taken.slot.val)
    | other =>
      match ordinaryTold other with
      | some ordinary => udpPullReading.up ordinary model
      | none => False
  down := udpPullReading.down
  deferred := udpPullReading.deferred
  failed := udpPullReading.failed
  waiting := udpPullReading.waiting
  released := udpPullReading.released

/-- A datagram the program sent and UDP took. -/
structure Datagram where
  slot : Usize
  to_ : sockets.udp.UdpTo
  srcPort : U16
  /-- The IP options that go with it. -/
  options : List U8
  data : List U8
  hop : Option U8
  df : DfMode
  /-- The source it goes from. Zero leaves it to the interface. -/
  source : addresses.Address
  /-- It goes from 0.0.0.0 by the socket's permission. -/
  permitted : Bool

inductive UdpItem where
  | accepted (datagram : Datagram)
  | ordinary (item : UdpEv)
  /-- What passed for a datagram that waited, or went from 0.0.0.0. -/
  | apart (item : UdpEv)

def acceptedIn (log : List UdpItem) : List Datagram :=
  log.filterMap fun
    | .accepted d => some d
    | _ => none

def ordinaryIn (log : List UdpItem) : List UdpEv :=
  log.filterMap fun
    | .ordinary item => some item
    | _ => none

def apartIn (log : List UdpItem) : List UdpEv :=
  log.filterMap fun
    | .apart item => some item
    | _ => none

/-- All that passed UDP's sides, in order. -/
def passedIn (log : List UdpItem) : List UdpEv :=
  log.filterMap fun
    | .ordinary item | .apart item => some item
    | .accepted _ => none

/-- How a datagram ended: it left as these octets, IP or Link refused it, or UDP did, for its source. -/
inductive Outcome where
  | sent (wire : List U8)
  | reported (why : fictionet_interface_datagrams.SendRefusal)
  | refused

/-- `request` asks IP to send `d`: from the source it names, or from one the interface chose, or, by
the permission, from 0.0.0.0. -/
structure AsksIp (d : Datagram) (request : IpSend U32 Leading) : Prop where
  destination : request.destination = d.to_.remote.address
  source : (toAddress d.source).zero = false → request.source = d.source
  permitted : request.initializing = d.permitted
  zero : (toAddress request.source).zero = d.permitted
  protocol : request.protocol = 17#u8
  tos : request.tos = 0#u8
  hop : request.hop_limit = d.hop
  df : request.df_mode = d.df
  /-- The options stand in front of the datagram, and the request says how many octets they are. -/
  count : request.options.len.val = d.options.length
  long : request.payload.val = d.options.length + 8 + d.data.length
  noLimit : request.receiver_limit = none

/-- The end `outcome` of `d` is what this item shows. -/
inductive Finishes (d : Datagram) : Outcome → UdpEv → Prop where
  | sent {request : IpSend U32 Leading} {wire datagram : List U8} {addrs : Udp.IpAddrs}
      (asks : AsksIp d request) (ends : SameIp request.source request.destination addrs)
      (front : wire = d.options ++ datagram)
      (octets : Udp.Encodes { addrs, options := bytes d.options }
        ⟨d.srcPort.val, d.to_.remote.port.val, bytes d.data⟩ (bytes datagram)) :
      Finishes d (.sent wire) (.down (.unit request wire))
  | reported (why : fictionet_interface_datagrams.SendRefusal) {report : Ab}
      (is : report = .IpResult (some d.slot) (.Refused why)) (item : UdpEv)
      (here : item = .up (.record report) ∨ item = .up (.answer (.inl (.inr (.pulled (.Up report)))))) :
      Finishes d (.reported why) item
  /-- UDP drops a datagram for its source alone: "When a host sends a UDP datagram, the source address MUST be (one of) the IP
  address(es) of the host" (RFC 1122 4.1.3.6). One that is too long goes to IP, which knows what its destination takes. -/
  | refused {report : Ab} (is : report = .Unsent d.slot .SourceNotLocal d.to_.remote.address) (item : UdpEv)
      (here : item = .up (.record report) ∨ item = .up (.answer (.inl (.inr (.pulled (.Up report)))))) :
      Finishes d .refused item

/-- The item ends a datagram. -/
def ends : UdpEv → Bool
  | .down (.unit _ _) => true
  | .up (.record (.IpResult (some _) (.Refused _))) | .up (.record (.Unsent _ _ _))
  | .up (.answer (.inl (.inr (.pulled (.Up (.IpResult (some _) (.Refused _)))))))
  | .up (.answer (.inl (.inr (.pulled (.Up (.Unsent _ _ _)))))) => true
  | _ => false

/-- What may pass beside the ordinary items: the end of a datagram, the request for one that IP did
not take, IP's refusal or "later", and the link address it waits for. -/
def MayPass (accepted : List Datagram) (item : UdpEv) : Prop :=
  ends item = true ∨ match item with
    | .down (.request request) => ∃ d ∈ accepted, AsksIp d request
    | .unsent _ | .deferred _ | .waiting _ => True
    | _ => False

/-- Each end in the record is that of one accepted datagram, in order; `ended` has their numbers in
the order of acceptance. A datagram ends once, and not before it was sent. -/
structure DatagramsRead (log : List UdpItem) (ended : List (Nat × Outcome)) : Prop where
  ends : List.Forall₂ (fun e item => ∃ d, (acceptedIn log)[e.1]? = some d ∧ Finishes d e.2 item) ended
    ((passedIn log).filter ends)
  once : (ended.map Prod.fst).Nodup
  apart : ∀ before item after, log = before ++ .apart item :: after → MayPass (acceptedIn before) item

/-- One call of UDP's user, as UDP's record has it with its answer. A send is not one of these: the
record keeps an accepted datagram as an item of its own. -/
inductive UdpCall where
  | bound (request : fictionet_interface_datagrams_with_ports.BindRequest)
      (port : fictionet_interface_datagrams_with_ports.ReceivePort) (slot : Usize)
  /-- `octets` is the data, and `options` what the IP header had beyond its fixed part. -/
  | received (slot : Usize) (held : fictionet_interface_datagrams_with_ports.Held Usize) (octets options : List U8)
  | closed (slot : Usize)
  /-- A bind, a close or a datagram that is not one of the call, or is of another socket. -/
  | else_ (call : UdpLayerSim.Qy) (answer : UdpLayerSim.An)
  /-- A call without its answer right after it. UDP answers a call before anything else passes. -/
  | unanswered (call : UdpLayerSim.Qy)

/-- The socket is the one that the call names, and the answer names it too: `udpReading.above` takes a socket's port from the
answers. What neither binds, closes nor gives a datagram is left out. -/
def udpCallOf (call : UdpLayerSim.Qy) (answer : UdpLayerSim.An) : Option UdpCall :=
  match call, answer with
  | (.Bind request, _), (some (.Bound (.Bound port) (some slot)), _) => some (.bound request port slot)
  | (.Receive slot, _), (some (.Received named (some held)), out) =>
    some (if named = slot then .received slot held (out.val.take held.datagram.data.val)
      ((out.val.drop held.datagram.data.val).take held.options.val) else .else_ call answer)
  | (.Close slot, _), (some (.Closed named), _) => some (if named = slot then .closed slot else .else_ call answer)
  | _, (some (.Bound (.Bound _) _), _) | _, (some (.Closed _), _) | _, (some (.Received _ (some _)), _) =>
    some (.else_ call answer)
  | _, _ => none

def udpCalls : List UdpEv → List UdpCall
  | .above (.call (.inl (.inl call))) :: .up (.answer (.inl (.inl answer))) :: rest =>
    (udpCallOf call answer).toList ++ udpCalls rest
  | .above (.call (.inl (.inl call))) :: rest => .unanswered call :: udpCalls rest
  | _ :: rest => udpCalls rest
  | [] => []

/-- What UDP was asked about the queues of a socket: their octets, and whether the socket has them. -/
structure Refit where
  slot : Nat
  octets : Nat
  done : Bool

def refitsIn : List UdpEv → List Refit
  | .above (.call (.inl (.inr (.refit slot size)))) :: .up (.answer (.inl (.inr (.refitted done)))) :: rest =>
    ⟨slot, size.octets, done⟩ :: refitsIn rest
  | _ :: rest => refitsIn rest
  | [] => []

end StackAccept
