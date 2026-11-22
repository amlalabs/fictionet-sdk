import RfcRefines
import IpTransport
import IpHostPaths

/-! # `rfc/ip` read as core's `Rfc`, for a whole host

`RfcFormIp.lean` reads the host rules of `rfc/ip` for a datagram that goes
up, a transport's IPv4 SEND, advice and the host's own path changes. A host
does more at IP's sides, and `rfc/ip` says what of each; this file reads
those rules too, as they are, over one state, so that every item a host's IP
takes or gives is an input or output of an event the RFC allows:

* a whole IPv4 datagram that is not an ICMP message the host accepts goes up
  by `Recv4` (RFC 791 3.3, RFC 1122 3.4), an IPv6 packet by `Recv6` (RFC 8200
  4), as in `RfcFormIp`;
* a malformed IPv6 packet addressed to this node may be answered by a
  Parameter Problem as `Icmp6RejectionReport` allows (RFC 8200 4, 4.2, 4.4,
  4.5; RFC 4443 2.4 (e), (f));
* an accepted ICMP message is passed to the transport its quote names by
  `RecvIcmp4` and `RecvIcmp6` (RECV_ICMP, RFC 1122 3.2.2, 3.4; RFC 4443 2.4
  (d)) and answered by the protocol spec's receive actions,
  `Icmp4AllowedAction` (RFC 792, RFC 1122 3.2.2.x: an Echo is answered by an
  Echo Reply, `EchoReplyFor`) and `Icmp6AllowedAction` (RFC 4443 4.1, 4.2,
  `Icmp6EchoReplyFor`);
* a datagram IP passed up that the transports hand back (the demultiplexer
  above IP has no transport for its protocol, or the transport no port for
  it) may be answered with Destination Unreachable, Protocol or Port
  Unreachable (RFC 791 3.3, RFC 1122 3.2.2.1 and 4.1.3.1; RFC 4443 3.1),
  only as `Icmp4ErrorResponse` and `Icmp6ReportFor` allow (RFC 1122 3.2.2,
  RFC 4443 2.4 (e), (f));
* a transport's SEND of an IPv4 datagram is sent or refused by `Ipv4Send`,
  its frames by `HandsLink4`, and its SEND result by `SendResultUp4` (RFC
  1122 2.4, 3.3.3, 3.4; RFC 791 3.3); of an IPv6 packet, by `HandsLink6`,
  `SendResultUp6` and `Ipv6DontFragmentHonored`, the packet an encoding
  (`Ipv6Encodes`) of the request's SEND parameters (RFC 1122 3.4, RFC 8200
  3). When the link below refuses a SEND, IP passes that error up as a local
  network error (`send4Unsent`, `send6Unsent`);
* an ICMP message the host decided to send leaves later, to a first hop of
  its path (`out`: `FirstHop`, `CacheAfterSend`, RFC 1122 3.3.1; within the
  link MTU, RFC 791 3.2), or is dropped if the link below refuses it
  (`outUnsent`, RFC 1122 3.2.2);
* advice, a link failure and the host's own path changes as in `RfcFormIp`.

Nothing is owed when no decided ICMP message is still to be sent
(`Finished`). An answer the RFC requires (an Echo Reply, RFC 1122 3.2.2.6
"MUST", RFC 4443 4.1 "MUST") is decided when its request arrives: the event
that takes the request is allowed only with an answer, unless the receive
action allows a discard.

**Not read here.** Fragments: `Recv4` and `Recv6` are stated on whole
datagrams; a fragment is passed to no transport by them, and reassembly
(RFC 791 3.2, RFC 1122 3.3.2 "MUST", RFC 8200 4.5) is a rule of its own
(`IpReassemble4`, `IpReassemble6`, the host's `Reassembly`) that `rfc/ip`
states as contracts on a reassembler, with no host transition. A reading of a
host that reassembles adds those events over this state; until then this
reading leaves fragments out, and says so. -/

open Machines

namespace FictionetSpec.Ip.Host.Whole

open FictionetSpec.Ip (Ipv4Datagram Icmp4Action Icmp6Action Icmp4ErrorContext Ipv4Arrival
  Ipv6Arrival Icmp4ErrorResponse Icmp6ReportFor Icmp6RejectionReport Icmp4AllowedAction
  Icmp6AllowedAction Icmp4Cause Icmp6Cause Ipv4Encodes Ipv6Encodes Ipv6Error ipv4Meaning
  icmp4Meaning natBytes)

/-- The host's state as `rfc/ip` reads it: its paths (`HostPaths`), the ICMP
messages it decided to send and has not sent, in order, and when it sent its
ICMPv6 errors (RFC 4443 2.4 (f)). -/
structure State where
  paths : HostPaths
  owed : List StackBoundary.Frame
  errors6 : List Nat

/-- A host starts with its paths' initial state, nothing owed and no error
sent. -/
def State.Initial (q : State) : Prop := q.paths.Initial ∧ q.owed = [] ∧ q.errors6 = []

/-- Why the transports hand a datagram back: no transport takes its protocol
(RFC 791 3.3, "the user addressed does not exist"; RFC 1122 3.2.2.1, "the
designated transport protocol is not supported"), or the transport has no
port for it (RFC 1122 4.1.3.1). -/
inductive HandBack where
  | noTransport
  | noPort
  deriving DecidableEq

/-- What IP takes from below: a link-layer arrival/failure, or a SEND refusal
from the link below. -/
inductive Below where
  | input (i : StackBoundary.IpInput (List UInt8))
  | unsent (why : StackBoundary.SendRefusal)

/-- What IP hands up: a received datagram or ICMP error for a transport, or a
SEND refusal (RFC 791 3.3, RFC 1122 3.4). -/
inductive Up where
  | upward (u : Upward)
  | refused (why : StackBoundary.SendRefusal)

/-- What the transports hand IP: a SEND, advice, or a datagram IP passed up
(its octets as IP had them), handed back. -/
inductive FromTransport where
  | send (req : Send)
  | advice (sense : Advice) (k : PathKey)
  | handBack (p : List UInt8) (why : HandBack)

/-- What IP hands down to the link: a frame, or a frame request the link
refused before octets were written. -/
inductive Down where
  | frame (f : StackBoundary.Frame)
  | request (nextHop : List UInt8) (bytes tos : Nat)

/-- What RFC 1122 and RFC 4443 leave to the host and the host fixes once:
whether it implements Timestamp (RFC 1122 3.2.2.8, MAY; "a fixed node
setting", `Icmp4AllowedAction`), which ICMPv6 types it hands to a protocol
that defines them (RFC 4443 2.4 (b)), and the parameters of its ICMPv6 error
rate limit (RFC 4443 2.4 (f), MUST). -/
structure Choices where
  timestamps : Bool
  recognizes6 : Nat → Bool
  burst : Nat
  perSecond : Nat

/-- The IPv4 path a datagram's octets name: its source, destination and
Type of Service (`sendKey`'s key for a SEND). -/
def key4 (b : List UInt8) : PathKey := ⟨false, source4 b, destination4 b, FictionetSpec.Ip.v4Tos b⟩

/-- The IPv6 path a packet's octets name (`HandsLink6`'s key). -/
def key6 (b : List UInt8) : PathKey := ⟨true, source6 b, destination6 b, trafficClass6 b⟩

/-- The frame `f` carries the IPv4 datagram `d`: its octets encode `d` and its
TOS is `d`'s (RFC 1122 2.4, `HandsLink4`). The next hop is checked when it
leaves (`Step.out`). -/
def Carries4 (d : Ipv4Datagram) (f : StackBoundary.Frame) : Prop :=
  Ipv4Encodes d f.bytes ∧ f.tos = d.header.tos.toNat

/-- The context of IPv4 ICMP errors at this host (`Icmp4ErrorContext`): a
host, the broadcasts of its connected networks, its addresses, and the
transport protocols it supports, `supports`. -/
def errorContext4 (cfg : HostConfig) (supports : Nat → Bool) : Icmp4ErrorContext where
  isRouter := false
  srcIsBroadcast a := cfg.broadcast4 (natBytes 4 a.toNat) = true
  host := hostAddresses cfg
  supportsProtocol := supports
  arrivalNetwork a := ∃ l, cfg.local4 l = true ∧ sameNet4 cfg l (natBytes 4 a.toNat) = true
  requiredOptionAbsent _ := False

/-- How an accepted IPv4 ICMP message `p` is answered (`Icmp4AllowedAction`
with this host's addresses, routes, its fixed choices and a send limit of
EMTU_S for the reply's path; it originates no Echo of its own), and what
the answer leaves: an Echo or Timestamp Reply owed as `owe`, a Redirect's
route change, or nothing. A message `rfc/ip` does not accept (`ValidIcmp`)
is discarded. -/
def Answer4 (cfg : HostConfig) (ch : Choices) (st : HostPaths) (p : List UInt8)
    (link : StackBoundary.LinkCast) (act : Icmp4Action) (owe : Option StackBoundary.Frame)
    (st' : HostPaths) : Prop :=
  (IcmpAccepted4 cfg p link →
    ∃ d x spec, ipv4Meaning p = some d ∧ icmp4Meaning d.payload = some x ∧
      SpecDest cfg false (destination4 p) spec ∧
      ∃ rAt tAt rc tc, Icmp4AllowedAction (hostAddresses cfg)
        (fun g => ∃ l, cfg.local4 l = true ∧ sameNet4 cfg l (natBytes 4 g.toNat) = true)
        (fun dst => (st.route ⟨false, (spec.getD []), natBytes 4 dst.toNat, 0⟩).map
          (fun e => addr4 e.gateway))
        (addr4 (spec.getD [])) (some (st.sendLimit cfg (key4 p))) rAt tAt rc tc ch.timestamps []
        d x act) ∧
  (¬ IcmpAccepted4 cfg p link → act = .discard) ∧
  match act with
  | .reply out => (∃ f, owe = some f ∧ Carries4 out f) ∧ st' = st
  | .updateRoute dst g _ => owe = none ∧
      ∃ k, k.destination = natBytes 4 dst.toNat ∧
        RedirectReceived4 cfg st (source4 p) k (natBytes 4 g.toNat) st'
  | _ => owe = none ∧ st' = st

/-- How an accepted ICMPv6 message is answered (`Icmp6AllowedAction` with this
node's addresses and fixed choices; a Packet Too Big that does not quote a
packet this node sent, or reports less than 1280 octets, is refused, RFC 8201
4), and the Echo Reply owed. -/
def Answer6 (cfg : HostConfig) (ch : Choices) (p : List UInt8) (position : Nat)
    (act : Icmp6Action) (owe : Option StackBoundary.Frame) : Prop :=
  (∃ x refused, FictionetSpec.Ip.icmp6Meaning (slice p position (limit6 p - position)) = some x ∧
    Icmp6AllowedAction (protocolConfig6 cfg) ch.recognizes6 refused (nodeAddresses cfg)
      (addr6 (source6 p)) (addr6 (destination6 p)) (slice p position (limit6 p - position)) x act) ∧
  match act with
  | .reply out => ∃ f, owe = some f ∧ f.bytes = out ∧ f.tos = trafficClass6 out
  | _ => owe = none

/-- The IPv6 answer to a rejected packet `p` addressed to this node that failed
with error `e` at `now`, after errors sent at `past`: what
`Icmp6RejectionReport` allows (RFC 8200 4, 4.2, 4.4, 4.5; RFC 4443 2.4). -/
def Reject6 (cfg : HostConfig) (ch : Choices) (now : Nat) (past : List Nat) (p : List UInt8)
    (group : Bool) (e : Ipv6Error) (owe : Option StackBoundary.Frame) : Prop :=
  Addressed6 cfg p ∧
  ∃ report, Icmp6RejectionReport (protocolConfig6 cfg) (nodeAddresses cfg)
    ⟨p, group, cfg.anycast6 (source6 p)⟩ e ch.burst ch.perSecond now past report ∧
    match report, owe with
    | none, none => True
    | some (out, _), some f => f.bytes = out ∧ f.tos = trafficClass6 out
    | _, _ => False

/-- The IPv4 answer to a datagram `p` handed back for `why`: none, or a
Protocol or Port Unreachable `Icmp4ErrorResponse` allows (RFC 1122 3.2.2
forbids one for a broadcast, a link broadcast, an ICMP error, a source that
is not one host). The transports above have the datagram's protocol exactly
when `why` is not `noTransport`. The offending datagram is read as
`Ipv4Arrival.octets` states it: "as received, up to Total Length"
(`datagram4`, as `rfc/ip`'s own RECV builds its error context). -/
def HandBack4 (cfg : HostConfig) (p : List UInt8) (link : StackBoundary.LinkCast) (why : HandBack)
    (owe : Option StackBoundary.Frame) : Prop :=
  match owe with
  | none => True
  | some f => ∃ out x, Carries4 out f ∧
      Icmp4ErrorResponse (errorContext4 cfg (fun n => decide (n ≠ v4Protocol p ∨ why ≠ .noTransport)))
        ⟨datagram4 p, link, broadcastTo4 cfg (destination4 p)⟩
        (match why with
          | .noTransport => Icmp4Cause.protocolUnreachable
          | .noPort => Icmp4Cause.portUnreachable) out x

/-- The IPv6 answer to a packet `p` handed back for `why` at `now`, after
errors sent at `past`: what `Icmp6ReportFor` allows with this node's rate
limit, a Port Unreachable (RFC 4443 3.1), or for no transport a Parameter
Problem, unrecognized Next Header (RFC 8200 4: "the node should discard the
packet and send an ICMP Parameter Problem message ... with an ICMP Code value
of 1"), the packet's upper-layer protocol then being one the node does not
recognize (the protocol spec's `Ipv6Config`, read with that protocol taken
out). Neither is required (RFC 4443 3.1, RFC 8200 4: "should"). -/
def HandBack6 (cfg : HostConfig) (ch : Choices) (now : Nat) (past : List Nat) (p : List UInt8)
    (group : Bool) (why : HandBack) (owe : Option StackBoundary.Frame) : Prop :=
  ∃ protocol position, Accepted6 cfg p protocol position ∧
    let cfg' := match why with
      | .noTransport => { cfg with upper6 := fun n => decide (n ≠ protocol) && cfg.upper6 n }
      | .noPort => cfg
    ∃ cause report, (why = .noPort → cause = Icmp6Cause.portUnreachable) ∧
      (why = .noTransport → ∃ ptr, cause = Icmp6Cause.headerError (.nextHeaderUnrecognized ptr)) ∧
      Icmp6ReportFor (protocolConfig6 cfg') (nodeAddresses cfg) ⟨p, group, cfg.anycast6 (source6 p)⟩
        cause False ch.burst ch.perSecond now past report ∧
      match report, owe with
      | none, none => True
      | some (out, _), some f => f.bytes = out ∧ f.tos = trafficClass6 out
      | _, _ => False

/-- An IPv6 packet a SEND `req` makes: an encoding of a packet whose source,
destination, Traffic Class, Hop Limit (or the default, RFC 8200 3) and
upper-layer protocol are the request's, carrying its payload (RFC 1122 3.4
SEND, read for IPv6; RFC 8200 3). -/
def Sends6 (cfg : HostConfig) (req : Send) (f : StackBoundary.Frame) : Prop :=
  ∃ pk off, Ipv6Encodes (protocolConfig6 cfg) pk f.bytes ∧ pk.tail = .upper req.protocol off ∧
    pk.header.src = addr6 req.source ∧ pk.header.dst = addr6 req.destination ∧
    pk.header.trafficClass.toNat = req.tos ∧
    pk.header.hopLimit.toNat = req.hopLimit.getD cfg.defaultHopLimit ∧ pk.body = req.payload

/-- What happens at IP's sides. -/
inductive Ev where
  | recv4 (p : List UInt8) (link : StackBoundary.LinkCast) (out : Upward)
  | recv6 (p : List UInt8) (group : Bool) (out : Upward)
  | reject6 (now : Nat) (p : List UInt8) (group : Bool) (e : Ipv6Error)
      (owe : Option StackBoundary.Frame)
  | icmp4 (p : List UInt8) (link : StackBoundary.LinkCast) (out : Upward) (act : Icmp4Action)
      (owe : Option StackBoundary.Frame)
  | icmp6 (p : List UInt8) (group : Bool) (out : Upward) (act : Icmp6Action)
      (owe : Option StackBoundary.Frame)
  | handBack4 (p : List UInt8) (link : StackBoundary.LinkCast) (why : HandBack)
      (owe : Option StackBoundary.Frame)
  | handBack6 (now : Nat) (p : List UInt8) (group : Bool) (why : HandBack)
      (owe : Option StackBoundary.Frame)
  | send4 (now clockMs : Nat) (req : Send) (r : Ipv4SendResult) (frames : List StackBoundary.Frame)
      (u : StackBoundary.SendResult)
  | send4Unsent (now clockMs : Nat) (req : Send) (why : StackBoundary.SendRefusal)
      (nextHop : List UInt8) (bytes tos : Nat)
  | send6 (now : Nat) (req : Send) (frames : List StackBoundary.Frame) (u : StackBoundary.SendResult)
  | send6Unsent (now : Nat) (req : Send) (why : StackBoundary.SendRefusal)
      (nextHop : List UInt8) (bytes tos : Nat)
  | out (f : StackBoundary.Frame)
  | outUnsent (f : StackBoundary.Frame) (why : StackBoundary.SendRefusal)
  | advice (sense : Advice) (k : PathKey)
  | linkFailure (f : StackBoundary.LinkFailure)
  | raise (now : Nat) (k : PathKey) (pmtu : Nat)
  | forget (now : Nat) (k : PathKey)

/-- The owed messages after one more decided: `owe` at the back. -/
def State.owe (q : State) (paths : HostPaths) (owe : Option StackBoundary.Frame) : State :=
  { q with paths := paths, owed := q.owed ++ owe.toList }

/-- One event, over the state, by the rules of `rfc/ip`. An IPv4 datagram of
protocol 1 the host accepts goes to ICMP processing (`icmp4`), any other to
RECV (`recv4`); an IPv6 packet whose upper-layer header is ICMPv6 likewise,
and a rejected IPv6 packet may earn a Parameter Problem (`reject6`). -/
def Step (cfg : HostConfig) (ch : Choices) (q : State) : Ev → State → Prop
  | .recv4 p link out, q' =>
      Recv4 cfg p link out ∧ ¬ (FictionetSpec.Ip.v4Protocol p = 1 ∧ Accepted4 cfg p link) ∧ q' = q
  | .recv6 p group out, q' =>
      Recv6 cfg p group out ∧ (¬ ∃ position, Accepted6 cfg p 58 position) ∧ q' = q
  | .reject6 now p group e owe, q' =>
      Reject6 cfg ch now q.errors6 p group e owe ∧
        q' = { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now)).toList }
  | .icmp4 p link out act owe, q' =>
      FictionetSpec.Ip.v4Protocol p = 1 ∧ Accepted4 cfg p link ∧ RecvIcmp4 cfg p link out ∧
        ∃ paths, Answer4 cfg ch q.paths p link act owe paths ∧ q' = q.owe paths owe
  | .icmp6 p _ out act owe, q' =>
      RecvIcmp6 cfg p out ∧ ∃ position, Accepted6 cfg p 58 position ∧
        Answer6 cfg ch p position act owe ∧ q' = q.owe q.paths owe
  | .handBack4 p link why owe, q' => HandBack4 cfg p link why owe ∧ q' = q.owe q.paths owe
  | .handBack6 now p group why owe, q' =>
      HandBack6 cfg ch now q.errors6 p group why owe ∧
        q' = { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now)).toList }
  | .send4 now clockMs req r frames u, q' =>
      r ≠ .localError ∧
        ∃ paths, Ipv4Send cfg q.paths now clockMs req r paths ∧ HandsLink4 cfg r frames ∧
          SendResultUp4 cfg q.paths clockMs req r u ∧ q' = { q with paths := paths }
  | .send4Unsent now clockMs req _ nextHop _ _, q' =>
      Ipv4Send cfg q.paths now clockMs req .localError q.paths ∧
        SendResultUp4 cfg q.paths clockMs req .localError (.refused .localNetwork) ∧
        FirstHop cfg q.paths (sendKey req) nextHop ∧ q' = q
  | .send6 now req frames u, q' =>
      req.ipv6 = true ∧ SendResultUp6 cfg q.paths req frames u ∧
        Ipv6DontFragmentHonored req frames u ∧ (∀ f ∈ frames, Sends6 cfg req f) ∧
        ∃ paths, (frames = [] ∧ paths = q.paths ∨
          ∃ f, frames = [f] ∧ HandsLink6 cfg q.paths now f paths) ∧ q' = { q with paths := paths }
  | .send6Unsent _ req _ nextHop _ _, q' =>
      req.ipv6 = true ∧ SendResultUp6 cfg q.paths req [] (.refused .localNetwork) ∧
        Ipv6DontFragmentHonored req [] (.refused .localNetwork) ∧
        FirstHop cfg q.paths (sendKey req) nextHop ∧ q' = q
  | .out f, q' =>
      ∃ rest paths, q.owed = f :: rest ∧ f.bytes.length ≤ (if f.bytes.length ≥ 40 ∧
          FictionetSpec.Ip.byteAt f.bytes 0 / 16 = 6 then cfg.mtu6 else cfg.mtu4) ∧
        (let k := if FictionetSpec.Ip.byteAt f.bytes 0 / 16 = 6 then key6 f.bytes else key4 f.bytes
         FirstHop cfg q.paths k f.nextHop ∧ CacheAfterSend cfg q.paths k f.nextHop paths) ∧
        q' = { q with owed := rest, paths := paths }
  | .outUnsent f _, q' =>
      ∃ rest, q.owed = f :: rest ∧ q' = { q with owed := rest }
  | .advice sense k, q' => ∃ paths, AdviceReceived cfg q.paths sense k paths ∧ q' = { q with paths := paths }
  | .linkFailure f, q' => ∃ paths, LinkFailureReceived q.paths f paths ∧ q' = { q with paths := paths }
  | .raise now k pmtu, q' => ∃ paths, PmtuRaised cfg q.paths now k pmtu paths ∧ q' = { q with paths := paths }
  | .forget now k, q' => ∃ paths, PathForgotten q.paths now k paths ∧ q' = { q with paths := paths }

/-- The host rules of `rfc/ip` as core reads an RFC spec, for a whole host.
Below is what the link hands IP (an arrival/failure, or a SEND refusal),
above what the transports hand it, up a datagram, ICMP error or SEND refusal
for a transport, down a frame or frame request to the link. -/
def whole (cfg : HostConfig) (ch : Choices) : Rfc Ev Below Up FromTransport Down :=
  Rfc.ofSteps State.Initial (Step cfg ch) (fun q => q.owed = [])
    (fun
      | .recv4 p link _ | .icmp4 p link .. => [.input (.ipv4 p link)]
      | .recv6 p group _ | .reject6 _ p group .. | .icmp6 p group .. => [.input (.ipv6 p group)]
      | .linkFailure f => [.input (.failure f)]
      | .send4Unsent _ _ _ why .. | .send6Unsent _ _ why .. | .outUnsent _ why => [.unsent why]
      | _ => [])
    (fun
      | .send4 _ _ req .. | .send4Unsent _ _ req .. | .send6 _ req .. | .send6Unsent _ req .. =>
          [.send req]
      | .advice sense k => [.advice sense k]
      | .handBack4 p _ why _ | .handBack6 _ p _ why _ => [.handBack p why]
      | _ => [])
    (fun
      | .recv4 _ _ out | .recv6 _ _ out | .icmp4 _ _ out .. | .icmp6 _ _ out .. =>
          match out with
          | .none => []
          | o => [.upward o]
      | .send4 _ _ _ _ _ (.refused why) | .send6 _ _ _ (.refused why) => [.refused why]
      | .send4Unsent _ _ _ why .. | .send6Unsent _ _ why .. => [.refused why]
      | _ => [])
    (fun
      | .send4 _ _ _ _ frames _ | .send6 _ _ frames _ => frames.map .frame
      | .send4Unsent _ _ _ _ nh bytes tos | .send6Unsent _ _ _ nh bytes tos =>
          [.request nh bytes tos]
      | .out f => [.frame f]
      | .outUnsent f _ => [.request f.nextHop f.bytes.length f.tos]
      | _ => [])
    (fun
      | .reject6 now .. | .handBack6 now .. | .send4 now .. | .send4Unsent now ..
      | .send6 now .. | .send6Unsent now .. | .raise now .. | .forget now .. => some now
      | _ => none)

end FictionetSpec.Ip.Host.Whole
