import IpEngineSpec

/-!
# The ICMP responder: the engine's rules meet the protocol spec's contracts

The protocol spec (`IpProtoSpec`) states what a host may do with a received
ICMP or ICMPv6 message and when it may originate an error (RFC 792; RFC 1122
3.2.2; RFC 6633; RFC 4443 2.2, 2.4, 3, 4). The engine spec (`IpEngineSpec`)
states its own rules on octets: `IcmpAction`, `ErrorAction`, `mayReport4`,
`mayReport6`. This file joins the two. Every theorem takes only engine facts
as hypotheses and concludes a protocol predicate on values projected from the
engine's.

| Protocol contract | Theorem here |
| --- | --- |
| `Icmp4ErrorForbidden` (RFC 1122 3.2.2) | `mayReport4_not_forbidden` |
| `Icmp4ErrorSuppressed` for a host; link classification kept (RFC 1812 3.2, 4.3.2.7) | `mayReport4_not_suppressed`, `arrival4_link_multicast` |
| `Icmp4Quote`, own source, no Source Quench (RFC 1122 3.2.2; RFC 6633 3) | `errorAction4` |
| `Icmp6ErrorForbidden` (RFC 4443 2.4(e)) | `mayReport6_not_forbidden` |
| `Icmp6Quote`, `Icmp6SourceAddress`, rate-limit token (RFC 4443 2.2, 2.4(c), 2.4(f)) | `errorAction6` |
| `Icmp6NotForCongestion` (RFC 4443 3.1) | `congestion_originates_nothing` |
| `Icmp4AllowedAction` (RFC 792; RFC 1122 3.2.2.1-3.2.2.9) | `icmp4_action_allowed`, `icmpBad4_discard_allowed`, `received4_whole` |
| `Icmp6AllowedAction` (RFC 4443 2.4, 3, 4) | `icmp6_action_allowed`, `invokingProtocol_eq` |
| `EchoReplyFor`, before encoding (RFC 1122 3.2.2.6) | `echo4_reply` |
| `Icmp6EchoReplyFor`, before encoding (RFC 4443 2.2, 4.2) | `echo6_reply` |

The Echo Reply theorems state the reply the engine queues (`IcmpOutgoing`):
source, destination, identifier, sequence number and data. `EchoReplyFor` and
`Icmp6EchoReplyFor` speak of the encoded datagram; the step from the queued
reply to its octets (`Ipv4Encodes`, `Ipv6Encodes`, `Icmp4Encodes`,
`Icmp6Encodes`, and the return route of `ReturnRouteRule`) is not proved here.
`Icmp4ErrorFor` and `Icmp6ErrorFor` (the cause of each error) are not joined
either.
-/

namespace IpSpec.Interface

open FictionetSpec.Ip (byteAt be16 be32 slice natBytes v4Ihl v4TotalLength v4Protocol
  v4FragmentOffset Icmp4Message Icmp6Message)
open FictionetSpec.Ip (Icmp4ErrorForbidden Icmp4ErrorSuppressed Icmp4Quote Ipv4Arrival v4IsThisNetwork
  v4IsLimitedBroadcast v4IsMulticast v4IsLoopback v4IsClassE)

/-! ## Originating ICMP errors (RFC 1122 3.2.2) -/

/-- How a datagram the engine received looks to the protocol spec's error
rules: its octets, whether it came as a link-layer broadcast or multicast
(the link classification the engine received, RFC 1812 3.2), and whether its
destination is an IP broadcast address (`broadcastTo4`). -/
def arrival4 (cfg : Config) (d : List UInt8) (link : LinkCast) : Ipv4Arrival :=
  ⟨d, link == .broadcast, link == .multicast, broadcastTo4 cfg (destination4 d)⟩

theorem thisNetwork4_iff (a : List UInt8) (h : a.length = 4) :
    v4IsThisNetwork (addr4 a) ↔ byteAt a 0 = 0 := by
  have head := addr4_head a h
  simp only [v4IsThisNetwork]
  omega

theorem addr4_destination (d : List UInt8) :
    BitVec.ofNat 32 (FictionetSpec.Ip.v4Dst d) = addr4 (destination4 d) := by
  simp only [addr4, destination4, beNat_slice4, FictionetSpec.Ip.v4Dst]

theorem addr4_source (d : List UInt8) :
    BitVec.ofNat 32 (FictionetSpec.Ip.v4Src d) = addr4 (source4 d) := by
  simp only [addr4, source4, beNat_slice4, FictionetSpec.Ip.v4Src]

/-- RFC 1122 3.2.2: "An ICMP error message MUST NOT be sent as the result of
receiving: an ICMP error message, or a datagram destined to an IP broadcast or
IP multicast address, or a datagram sent as a link-layer broadcast, or a
non-initial fragment, or a datagram whose source address does not define a
single host". Whenever the engine's `mayReport4` allows an error about a
datagram, the protocol spec's `Icmp4ErrorForbidden` does not forbid it. -/
theorem mayReport4_not_forbidden (cfg : Config) (d : List UInt8) (b : LinkCast)
    (long : 20 ≤ d.length) (may : mayReport4 cfg d b = true) :
    ¬ Icmp4ErrorForbidden (hostAddresses cfg).directedBroadcast (arrival4 cfg d b) := by
  have dl : (destination4 d).length = 4 := by
    simp only [destination4, slice, List.length_take, List.length_drop]; omega
  have sl : (source4 d).length = 4 := by
    simp only [source4, slice, List.length_take, List.length_drop]; omega
  simp only [Icmp4ErrorForbidden, arrival4, addr4_destination, addr4_source,
    multicast4_iff _ dl, limited4_iff _ dl, thisNetwork4_iff _ sl, loopback4_iff _ sl,
    directed4_iff cfg _ sl, limited4_iff _ sl, multicast4_iff _ sl, classE4_iff _ sl,
    FictionetSpec.Ip.v4HeaderLen, FictionetSpec.Ip.icmp4IsErrorType, broadcastTo4]
  simp only [mayReport4, singleHost4, icmpError4, broadcastTo4] at may
  generalize destination4 d = dst at *
  generalize source4 d = src at *
  cases b <;> grind

/-- The engine is a host (RFC 1122), so its error rule is the protocol's
`Icmp4ErrorSuppressed` with `isRouter` false: whatever `mayReport4` allows,
that rule allows. -/
theorem mayReport4_not_suppressed (cfg : Config) (d : List UInt8) (b : LinkCast)
    (long : 20 ≤ d.length) (may : mayReport4 cfg d b = true) :
    ¬ Icmp4ErrorSuppressed false (hostAddresses cfg).directedBroadcast (arrival4 cfg d b) := by
  rintro (forbidden | ⟨router, -⟩)
  · exact mayReport4_not_forbidden cfg d b long may forbidden
  · cases router

/-- RFC 1812 3.2 and 4.3.2.7: two arrivals with the same IPv4 octets, one in
a link-layer unicast frame and one in a link-layer multicast frame, stay
distinct in the protocol's arrival, and a router's rule tells them apart:
it suppresses errors about the multicast one. -/
theorem arrival4_link_multicast (cfg : Config) (d : List UInt8) :
    arrival4 cfg d .unicast ≠ arrival4 cfg d .multicast ∧
    Icmp4ErrorSuppressed true (hostAddresses cfg).directedBroadcast (arrival4 cfg d .multicast) :=
  ⟨fun h => by simpa [arrival4] using congrArg Ipv4Arrival.linkLayerMulticast h,
    Or.inr ⟨rfl, rfl⟩⟩

open FictionetSpec.Ip (Icmp6Quote Icmp6SourceAddress Icmp6NotForCongestion Icmp4Action
  Icmp4AllowedAction Icmp4HasError icmp4Meaning icmpType icmpCode icmp4MinLength quotedProtocol
  Ipv4Datagram v4IsZeroBroadcast)

/-- RFC 1122 3.2.2: every IPv4 error the engine originates comes from one of
the host's own addresses, goes to the source of the offending datagram, and
quotes "the Internet header and at least the first 8 data octets of the
datagram that triggered the error ... unchanged from the received datagram"
(`Icmp4Quote`). RFC 6633 3: it is never a Source Quench. -/
theorem errorAction4 {cfg : Config} {s : Machine} {r : Report} {effect : IcmpEffect}
    (h : ErrorAction cfg s r effect) (v4 : r.ipv6 = false) :
    ∀ o ∈ effect.outgoing,
      (hostAddresses cfg).ownAddress (addr4 o.source) ∧
      o.destination = source4 r.invoking ∧
      ∃ quote, o.message = errorMessage r quote ∧ Icmp4Quote r.invoking quote ∧
        ∀ code original, o.message ≠ .v4 (.sourceQuench code original) := by
  cases h with
  | send source quote sourceValid enabled credit quoted bounded =>
      intro o member
      simp only [List.mem_singleton] at member
      subst member
      simp only [ErrorSource, v4, Bool.false_eq_true, ite_false] at sourceValid
      simp only [v4, Bool.false_eq_true, ite_false] at quoted
      refine ⟨(own4_iff cfg source sourceValid.1).mpr sourceValid.2.1, by simp [v4], quote, rfl,
        ⟨quoted.1, quoted.2⟩, ?_⟩
      intro code original
      simp only [errorMessage, v4, Bool.false_eq_true, ite_false]
      split <;> simp
  | limited => intro o member; exact absurd member List.not_mem_nil
  | disabled => intro o member; exact absurd member List.not_mem_nil
  | noSource => intro o member; exact absurd member List.not_mem_nil

/-- RFC 4443 2.2 and 2.4(c), (f): every ICMPv6 error the engine originates goes
to the source of the invoking packet, quotes as much of it as fits the minimum
MTU (`Icmp6Quote`, no extension headers on the error), has the source address
the protocol spec requires (`Icmp6SourceAddress`: the invoking destination
when that is one of the node's unicast addresses, otherwise one of its own
unicast addresses that is not anycast), and spends one rate-limit token. The
invoking packet is one the engine accepted, so its destination is not the
loopback address (`Addressed6`). -/
theorem errorAction6 {cfg : Config} {s : Machine} {r : Report} {effect : IcmpEffect}
    (h : ErrorAction cfg s r effect) (v6 : r.ipv6 = true) (long : 40 ≤ r.invoking.length)
    (notLoop : loopback6 (destination6 r.invoking) = false) :
    ∀ o ∈ effect.outgoing,
      o.destination = source6 r.invoking ∧ 1000 ≤ s.errorCredit ∧
      ∃ quote, o.message = errorMessage r quote ∧ Icmp6Quote 0 r.invoking quote ∧
        Icmp6SourceAddress (nodeAddresses cfg) (addr6 (destination6 r.invoking))
          (addr6 o.source) := by
  cases h with
  | send source quote sourceValid enabled credit quoted bounded =>
      intro o member
      simp only [List.mem_singleton] at member
      subst member
      simp only [ErrorSource, v6, ite_true] at sourceValid
      simp only [v6, ite_true] at quoted
      obtain ⟨sl, own, notGroup, notAny, specified, notLoopS, same⟩ := sourceValid
      have dl : (destination6 r.invoking).length = 16 := by
        simp only [destination6, slice, List.length_take, List.length_drop]; omega
      generalize destination6 r.invoking = d at *
      have dround := natBytes_addr6 d dl
      have sround := natBytes_addr6 source sl
      obtain ⟨shead, _⟩ := addr6_head source sl
      obtain ⟨dhead, _⟩ := addr6_head d dl
      refine ⟨by simp [v6], credit v6, quote, rfl, ⟨by decide, by rw [quoted]; rfl⟩, ?_⟩
      show Icmp6SourceAddress (nodeAddresses cfg) (addr6 d) (addr6 source)
      unfold Icmp6SourceAddress FictionetSpec.Ip.Ipv6NodeAddresses.unicastDst
      simp only [multicast6, beq_eq_false_iff_ne, ne_eq] at notGroup
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro zero
        have bytes : source = List.replicate 16 0 := by rw [← sround, zero]; decide
        rw [bytes] at specified; exact absurd specified (by decide)
      · simp only [FictionetSpec.Ip.v6IsMulticast, decide_eq_false_iff_not]; omega
      · rintro ⟨mine | one, notAnycast, _, _⟩
        · have mine' : cfg.own6 (natBytes 16 (addr6 d).toNat) = true := mine
          have any' : ¬ cfg.anycast6 (natBytes 16 (addr6 d).toNat) = true := notAnycast
          rw [dround] at mine' any'
          rw [same ⟨mine', by simpa using any'⟩]
        · simp only [FictionetSpec.Ip.v6Loopback] at one
          have bytes : d = List.replicate 15 0 ++ [1] := by rw [← dround, one]; decide
          rw [bytes] at notLoop; exact absurd notLoop (by decide)
      · intro _
        refine ⟨?_, ?_⟩
        · show cfg.own6 (natBytes 16 (addr6 source).toNat) = true
          rw [sround]; exact own
        · show ¬ cfg.anycast6 (natBytes 16 (addr6 source).toNat) = true
          rw [sround, notAny]; simp
  | limited => intro o member; exact absurd member List.not_mem_nil
  | disabled => intro o member; exact absurd member List.not_mem_nil
  | noSource => intro o member; exact absurd member List.not_mem_nil

/-- RFC 4443 3.1: "An ICMPv6 message MUST NOT be generated if a packet is
dropped due to congestion". When no result of a packet fits the storage
budget, the engine's admitted step leaves the whole machine as it was, so no
ICMP message is queued or sent. -/
theorem congestion_originates_nothing {cfg : Config} {s after : Machine} {m : Message}
    (h : Admitted cfg s m after)
    (congested : ¬ ∃ result, Transition cfg s m result ∧ result.Fits cfg)
    (originated : Bool)
    (observed : originated = true →
      after.icmpTransmitted ≠ s.icmpTransmitted ∨ after.errors ≠ s.errors ∨
      after.transmitted ≠ s.transmitted) :
    after = s ∧ Icmp6NotForCongestion true originated := by
  have same : after = s := by
    cases h with
    | accept action room => exact absurd ⟨_, action, room⟩ congested
    | congested => rfl
  subst same
  refine ⟨rfl, fun _ => ?_⟩
  cases originated with
  | false => rfl
  | true => rcases observed rfl with h | h | h <;> exact absurd rfl h

/-! ## Received ICMP messages (RFC 792; RFC 1122 3.2.2.1-3.2.2.9; RFC 6633) -/

/-- A message the engine accepted for ICMP processing has the protocol spec's
meaning, and the engine reads exactly that. -/
theorem icmp4Meaning_of_valid (c : Control) (v4 : c.ipv6 = false) (valid : ValidIcmp c) :
    icmp4Meaning c.bytes = some (icmp4Message c.bytes) := by
  obtain ⟨_, len, kind⟩ := valid
  simp only [v4, Bool.false_eq_true, ite_false, icmpError4, Bool.or_eq_true, beq_iff_eq] at kind
  unfold icmp4Meaning icmp4Message
  simp only [icmpType, icmpCode, icmp4MinLength]
  rcases kind with ⟨((((h | h) | h) | h) | h), _⟩ | h | h | ⟨h | h, long⟩ | ⟨h | h, long⟩ <;>
    first | (simp [h]; done) | (simp [h]; omega) | (simp [h]; exact ⟨len, rfl⟩)

/-- What one `IcmpEffect` of the engine is, as an action of the protocol spec.
Path MTU bookkeeping and its notices (RFC 1191) are beside the action. -/
inductive Shows4 (s : Machine) (c : Control) (effect : IcmpEffect) : Icmp4Action → Prop where
  | discard
      (silent : ∀ o ∈ effect.output, ∃ v src dst tos mtu, o = .pathMtuChanged v src dst tos mtu)
      (noReply : effect.outgoing = []) (noRoute : effect.routes = none) :
      Shows4 s c effect .discard
  | toTransport (e : TransportError) (x : Icmp4Message)
      (delivered : Output.transportError e ∈ effect.output)
      (whole : e.control = c) (message : e.message = .v4 x)
      (quote : e.originalHeader ++ e.quoted = errorQuote c)
      (noReply : effect.outgoing = []) (noRoute : effect.routes = none) :
      Shows4 s c effect (.toTransport e.protocol x)
  | toIcmpUser (x : Icmp4Message) (delivered : effect.output = [.icmpUser c (.v4 x)])
      (noReply : effect.outgoing = []) (noRoute : effect.routes = none) :
      Shows4 s c effect (.toIcmpUser x)
  | updateRoute (destination : List UInt8) (gateway : BitVec 32) (tos : Option Nat) (host : Bool)
      (routes : effect.routes = some
        (s.redirect false c.source destination tos (natBytes 4 gateway.toNat)).routes)
      (noReply : effect.outgoing = []) :
      Shows4 s c effect (.updateRoute (addr4 destination) gateway host)

/-- What the engine knows about an ICMP message it took from a datagram
addressed to this host: `Dispatch4.icmp` gives `accepted` and `specific`,
`Addressed4` gives `destined` and `source`, and `d` is the datagram's meaning
in the protocol spec. -/
structure Received4 (cfg : Config) (c : Control) (d : Ipv4Datagram) (specific : List UInt8) :
    Prop where
  valid : cfg.Valid
  family : c.ipv6 = false
  accepted : ValidIcmp c
  destined : destined4 cfg c.destination = true
  source : validSource4 cfg c.source = true
  sourceLength : c.source.length = 4
  destinationLength : c.destination.length = 4
  spec : c.specDest = some specific
  specific : SpecDest cfg false c.destination (some specific)
  payload : d.payload = c.bytes
  src : d.header.src = addr4 c.source
  dst : d.header.dst = addr4 c.destination

/-- RFC 1122 3.2.2.2: the new gateway is "on the same connected (sub-) net
through which the Redirect arrived", the network of its sender `source`: one
of the host's networks holds both. -/
def onArrivalNetwork4 (cfg : Config) (source : List UInt8) (gateway : BitVec 32) : Prop :=
  ∃ a, cfg.local4 a = true ∧ sameNet4 cfg a source = true ∧
    sameNet4 cfg a (natBytes 4 gateway.toNat) = true

/-- RFC 1122 3.2.2.2: "the current first-hop gateway for the specified
destination", as far as a Redirect in `c` is concerned: its sender, when the
route cache holds an entry for the destination (and the type of service, for
codes 2 and 3) through that sender, and none otherwise. -/
def currentGateway4 (s : Machine) (c : Control) (destination : BitVec 32) : Option (BitVec 32) :=
  match icmp4Message c.bytes with
  | .redirect code _ q =>
      if s.routes.any (·.redirected false c.source (natBytes 4 destination.toNat)
          (if code.toNat ≥ 2 then some (byteAt q 1) else none)) then some (addr4 c.source)
      else none
  | _ => none

theorem quotedProtocol_of_engine {q : List UInt8} {p position : Nat}
    (h : quotedProtocol4 q = some (p, position)) : quotedProtocol q = some p := by
  unfold quotedProtocol4 at h
  unfold quotedProtocol
  split at h
  · rename_i ok
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    have cond : q.length ≥ 20 ∧ FictionetSpec.Ip.v4Version q = 4 ∧ v4Ihl q ≥ 5 :=
      ⟨ok.1, ok.2.1, ok.2.2.1⟩
    simp only [cond, and_self, ite_true, h.1]
  · cases h

/-- When the engine cannot read the protocol from a quote, either the protocol
spec cannot either, or the quote is shorter than its own header says: the
protocol spec's may-reject error `shortQuote`. -/
theorem quotedProtocol_none_of_engine {c : Control} (len : 8 ≤ c.bytes.length)
    (kind : byteAt c.bytes 0 = 3 ∨ byteAt c.bytes 0 = 5 ∨ byteAt c.bytes 0 = 11 ∨
      byteAt c.bytes 0 = 12)
    (h : quotedProtocol4 (errorQuote c) = none) :
    quotedProtocol (errorQuote c) = none ∨ Icmp4HasError c.bytes .shortQuote := by
  unfold quotedProtocol4 at h
  unfold quotedProtocol
  by_cases ok : (errorQuote c).length ≥ 20 ∧ FictionetSpec.Ip.v4Version (errorQuote c) = 4 ∧
      v4Ihl (errorQuote c) ≥ 5
  · right
    have short : ¬ v4Ihl (errorQuote c) * 4 ≤ (errorQuote c).length := by
      intro fits
      have cond : 20 ≤ (errorQuote c).length ∧ byteAt (errorQuote c) 0 / 16 = 4 ∧
          5 ≤ v4Ihl (errorQuote c) ∧ v4Ihl (errorQuote c) * 4 ≤ (errorQuote c).length :=
        ⟨ok.1, ok.2.1, ok.2.2, fits⟩
      simp only [cond, and_self, ite_true] at h
      cases h
    have quote : c.bytes.drop 8 = errorQuote c := rfl
    have notFour : ¬ v4Ihl (errorQuote c) = 4 := by omega
    simp only [Icmp4HasError, icmpType, icmpCode, FictionetSpec.Ip.v4HeaderLen, quote,
      notFour, and_false, ite_false]
    exact ⟨by omega, len, by omega⟩
  · left
    simp only [ok, ite_false]

theorem reportReceived_outgoing (cfg : Config) (s : Machine) (c : Control) :
    (reportReceived cfg s c).outgoing = [] := by
  simp only [reportReceived, apply_ite IcmpEffect.outgoing, ite_self]

theorem reportReceived_routes (cfg : Config) (s : Machine) (c : Control) :
    (reportReceived cfg s c).routes = none := by
  simp only [reportReceived, apply_ite IcmpEffect.routes, ite_self]

/-- Besides Path MTU notices, the only thing a received IPv4 error produces is
its delivery to the transport the quote names. -/
theorem reportReceived4_output (cfg : Config) (s : Machine) (c : Control) (v4 : c.ipv6 = false)
    (o : Output) (member : o ∈ (reportReceived cfg s c).output) :
    (∃ v src dst tos mtu, o = .pathMtuChanged v src dst tos mtu) ∨
    ∃ p position, quotedProtocol4 (errorQuote c) = some (p, position) ∧
      o = .transportError ⟨c, p, (errorQuote c).take position, (errorQuote c).drop position,
        .v4 (icmp4Message c.bytes)⟩ := by
  simp only [reportReceived, v4, Bool.false_and, Bool.false_eq_true, ite_false,
    List.mem_append, List.mem_map] at member
  rcases member with ⟨e, _, rfl⟩ | member
  · exact Or.inl ⟨_, _, _, _, _, rfl⟩
  · right
    cases parsed : quotedProtocol4 (errorQuote c) with
    | none => rw [parsed] at member; exact absurd member List.not_mem_nil
    | some found =>
        rw [parsed] at member
        obtain ⟨p, position⟩ := found
        simp only [List.mem_singleton] at member
        exact ⟨p, position, rfl, member⟩

theorem reportReceived4_delivers (cfg : Config) (s : Machine) (c : Control) (v4 : c.ipv6 = false)
    (p position : Nat) (parsed : quotedProtocol4 (errorQuote c) = some (p, position)) :
    Output.transportError ⟨c, p, (errorQuote c).take position, (errorQuote c).drop position,
      .v4 (icmp4Message c.bytes)⟩ ∈ (reportReceived cfg s c).output := by
  simp only [reportReceived, v4, Bool.false_and, Bool.false_eq_true, ite_false,
    List.mem_append, parsed, List.mem_singleton, or_true]

theorem redirect_shape {b : List UInt8} {code : BitVec 8} {gateway : BitVec 32}
    {q : List UInt8} (h : icmp4Message b = .redirect code gateway q) :
    byteAt b 0 = 5 ∧ q = b.drop 8 := by
  unfold icmp4Message at h
  split at h <;> simp at h
  rename_i kind
  exact ⟨kind, h.2.2.symm⟩

/-- What every allowed action needs first: the specific-destination address
is one of the host's own, it is the destination itself unless that is a
broadcast or multicast address, and the message has its protocol meaning. -/
theorem received4_prefix {cfg : Config} {c : Control} {d : Ipv4Datagram} {specific : List UInt8}
    (r : Received4 cfg c d specific) :
    (hostAddresses cfg).ownAddress (addr4 specific) ∧
    (¬ (v4IsLimitedBroadcast d.header.dst ∨ v4IsZeroBroadcast d.header.dst ∨
        (hostAddresses cfg).directedBroadcast d.header.dst ∨ v4IsMulticast d.header.dst) ∧
      ¬ v4IsThisNetwork d.header.dst → addr4 specific = d.header.dst) ∧
    icmp4Meaning d.payload = some (icmp4Message c.bytes) ∧
    ((broadcastTo4 cfg c.destination || multicast4 c.destination) = true →
      v4IsLimitedBroadcast d.header.dst ∨ v4IsZeroBroadcast d.header.dst ∨
        (hostAddresses cfg).directedBroadcast d.header.dst ∨ v4IsMulticast d.header.dst) := by
  have dl := r.destinationLength
  have group : (v4IsLimitedBroadcast d.header.dst ∨ v4IsZeroBroadcast d.header.dst ∨
      (hostAddresses cfg).directedBroadcast d.header.dst ∨ v4IsMulticast d.header.dst) ↔
      (broadcastTo4 cfg c.destination || multicast4 c.destination) = true := by
    simp only [r.dst, limited4_iff _ dl, zero4_iff _ dl, directed4_iff cfg _ dl,
      multicast4_iff _ dl, broadcastTo4, Bool.or_eq_true]
    grind
  have spec := r.specific
  have destined := r.destined
  simp only [SpecDest, Bool.false_eq_true, ite_false] at spec
  simp only [destined4] at destined
  refine ⟨?_, ?_, by rw [r.payload]; exact icmp4Meaning_of_valid c r.family r.accepted,
    group.mpr⟩
  · by_cases g : (broadcastTo4 cfg c.destination || multicast4 c.destination) = true
    · simp only [g, ite_true] at spec
      have mine := spec.1 specific rfl
      exact (own4_iff cfg specific (r.valid.local4 specific mine).1).mpr mine
    · simp only [g, Option.some.injEq] at spec
      rw [spec]
      exact (own4_iff cfg _ dl).mpr (by grind)
  · rintro ⟨notGroup, _⟩
    have g : ¬ (broadcastTo4 cfg c.destination || multicast4 c.destination) = true :=
      fun h => notGroup (group.mpr h)
    simp only [g, Option.some.injEq] at spec
    rw [spec, r.dst]

/-- A received Destination Unreachable, Time Exceeded or Parameter Problem
"MUST be reported to the transport layer" named by the quoted header (RFC
1122 3.2.2.1, 3.2.2.4, 3.2.2.5). -/
theorem error4_allowed {cfg : Config} {s : Machine} {c : Control} {d : Ipv4Datagram}
    {specific : List UInt8} (r : Received4 cfg c d specific)
    (kind : byteAt c.bytes 0 = 3 ∨ byteAt c.bytes 0 = 11 ∨ byteAt c.bytes 0 = 12)
    (emtuS receivedAt transmittedAt : Option Nat) (receivedClock transmittedClock : Nat)
    (echoes : List (BitVec 16 × BitVec 16 × BitVec 32)) (act : Icmp4Action)
    (rule : match quotedProtocol (errorQuote c) with
      | some p => act = .toTransport p (icmp4Message c.bytes)
      | none => act = .discard) :
    Icmp4AllowedAction (hostAddresses cfg) (onArrivalNetwork4 cfg c.source) (currentGateway4 s c)
      (addr4 specific) emtuS receivedAt transmittedAt receivedClock transmittedClock false
      echoes d (icmp4Message c.bytes) act := by
  obtain ⟨own, same, meaning, _⟩ := received4_prefix r
  unfold Icmp4AllowedAction
  rcases kind with k | k | k
  · obtain ⟨code, mtu, message⟩ : ∃ code mtu,
        icmp4Message c.bytes = .destinationUnreachable code mtu (errorQuote c) := by
            unfold icmp4Message; rw [k]; exact ⟨_, _, rfl⟩
    rw [message] at rule meaning ⊢
    exact ⟨own, same, meaning, rule⟩
  · obtain ⟨code, message⟩ : ∃ code, icmp4Message c.bytes = .timeExceeded code (errorQuote c) := by
            unfold icmp4Message; rw [k]; exact ⟨_, rfl⟩
    rw [message] at rule meaning ⊢
    exact ⟨own, same, meaning, rule⟩
  · obtain ⟨code, pointer, message⟩ : ∃ code pointer,
        icmp4Message c.bytes = .parameterProblem code pointer (errorQuote c) := by
            unfold icmp4Message; rw [k]; exact ⟨_, _, rfl⟩
    rw [message] at rule meaning ⊢
    exact ⟨own, same, meaning, rule⟩

/-- RFC 792, RFC 1122 3.2.2.1-3.2.2.9 and RFC 6633: what the engine does with
a received ICMP message, other than answering an Echo, is an action the
protocol spec's `Icmp4AllowedAction` allows. The one exception is an error or
Redirect whose quote is shorter than its own header says: the engine discards
it, which the protocol spec allows a receiver as the may-reject error
`shortQuote`. The Echo case names the reply the engine queues; `echo4_reply`
states what that reply holds. The engine's Timestamp service is off (RFC 1122
3.2.2.8, a MAY), so `timestampImplemented` is false. -/
theorem icmp4_action_allowed {cfg : Config} {s : Machine} {c : Control} {d : Ipv4Datagram}
    {specific : List UInt8} {effect : IcmpEffect} (r : Received4 cfg c d specific)
    (h : IcmpAction cfg s c effect)
    (emtuS receivedAt transmittedAt : Option Nat) (receivedClock transmittedClock : Nat)
    (echoes : List (BitVec 16 × BitVec 16 × BitVec 32)) :
    (∃ code id sq data, icmp4Message c.bytes = .echo code id sq data ∧
      singleHost4 cfg c.source = true ∧
      effect = { outgoing := [echoReply4 cfg s c specific id sq data] }) ∨
    ∃ act, Shows4 s c effect act ∧
      (Icmp4AllowedAction (hostAddresses cfg) (onArrivalNetwork4 cfg c.source) (currentGateway4 s c)
        (addr4 specific) emtuS receivedAt transmittedAt receivedClock transmittedClock false
        echoes d (icmp4Message c.bytes) act ∨
       (act = .discard ∧ Icmp4HasError c.bytes .shortQuote)) := by
  obtain ⟨own, same, meaning, group⟩ := received4_prefix r
  have v4 := r.family
  have silent : ∀ o ∈ ({} : IcmpEffect).output,
      ∃ v src dst tos mtu, o = Output.pathMtuChanged v src dst tos mtu :=
    fun o member => absurd member List.not_mem_nil
  cases h with
  | echo4 code id sq data source family message specific' replyable =>
      left
      have same' : source = specific := Option.some.inj (specific'.symm.trans r.spec)
      subst same'
      exact ⟨code, id, sq, data, message, replyable, rfl⟩
  | echo4Group code id sq data family message grp =>
      right
      refine ⟨.discard, .discard silent rfl rfl, Or.inl ?_⟩
      unfold Icmp4AllowedAction
      rw [message] at meaning ⊢
      exact ⟨own, same, meaning, Or.inr ⟨rfl, Or.inl (group grp)⟩⟩
  | echo6 code id sq data source family => rw [v4] at family; cases family
  | echo4NoDestination code id sq data family message invalid =>
      right
      refine ⟨.discard, .discard silent rfl rfl, Or.inl ?_⟩
      have zero : v4IsThisNetwork d.header.src := by
        rw [r.src]
        refine (thisNetwork4_iff _ r.sourceLength).mpr ?_
        have valid := r.source
        simp only [validSource4] at valid
        simp only [singleHost4] at invalid
        grind
      unfold Icmp4AllowedAction
      rw [message] at meaning ⊢
      exact ⟨own, same, meaning, Or.inr ⟨rfl, Or.inr zero⟩⟩
  | echo6NoDestination code id sq data family => rw [v4] at family; cases family
  | error4 family kind =>
      right
      cases parsed : quotedProtocol4 (errorQuote c) with
      | none =>
          refine ⟨.discard, .discard ?_ (reportReceived_outgoing cfg s c)
            (reportReceived_routes cfg s c), ?_⟩
          · intro o member
            rcases reportReceived4_output cfg s c v4 o member with notice | ⟨p, position, found, _⟩
            · exact notice
            · rw [parsed] at found; cases found
          · rcases quotedProtocol_none_of_engine r.accepted.2.1
                (by rcases kind with k | k | k <;> simp [k]) parsed with none' | short
            · exact Or.inl (error4_allowed r kind _ _ _ _ _ _ _ (by rw [none']))
            · exact Or.inr ⟨rfl, short⟩
      | some found =>
          obtain ⟨p, position⟩ := found
          refine ⟨.toTransport p (icmp4Message c.bytes),
            Shows4.toTransport ⟨c, p, (errorQuote c).take position, (errorQuote c).drop position,
              .v4 (icmp4Message c.bytes)⟩ (icmp4Message c.bytes)
              (reportReceived4_delivers cfg s c v4 p position parsed) rfl rfl
              (List.take_append_drop _ _) (reportReceived_outgoing cfg s c)
              (reportReceived_routes cfg s c), Or.inl ?_⟩
          exact error4_allowed r kind _ _ _ _ _ _ _ (by rw [quotedProtocol_of_engine parsed])
  | error6 family => rw [v4] at family; cases family
  | redirect4 code gateway q family message known complete valid =>
      right
      refine ⟨.updateRoute (addr4 (destination4 q)) gateway (decide (code.toNat = 1 ∨ code.toNat = 3)),
        Shows4.updateRoute (destination4 q) gateway _ _ rfl rfl, Or.inl ?_⟩
      have named : quotedProtocol q ≠ none := by
        cases found : quotedProtocol4 q with
        | none => exact absurd found complete
        | some pair => rw [quotedProtocol_of_engine (p := pair.1) (position := pair.2) found]; simp
      unfold Icmp4AllowedAction
      rw [message] at meaning ⊢
      exact ⟨own, same, meaning, Or.inl ⟨known, named, by rw [addr4_destination]⟩⟩
  | redirect4Bad code gateway q family message bad =>
      right
      refine ⟨.discard, .discard silent rfl rfl, ?_⟩
      obtain ⟨five, quote⟩ := redirect_shape message
      have quote' : q = errorQuote c := quote
      by_cases parsed : quotedProtocol4 q = none
      · rw [quote'] at parsed
        rcases quotedProtocol_none_of_engine r.accepted.2.1 (by simp [five]) parsed with
          none' | short
        · left
          unfold Icmp4AllowedAction
          rw [message] at meaning ⊢
          exact ⟨own, same, meaning, Or.inr (Or.inr ⟨Or.inl (quote' ▸ none'), rfl⟩)⟩
        · exact Or.inr ⟨rfl, short⟩
      · left
        unfold Icmp4AllowedAction
        rw [message] at meaning ⊢
        refine ⟨own, same, meaning, ?_⟩
        by_cases big : 3 < code.toNat
        · exact Or.inr (Or.inr ⟨Or.inr big, rfl⟩)
        · refine Or.inr (Or.inl ⟨?_, rfl⟩)
          have invalid : ¬ RedirectValid cfg s false c.source (destination4 q)
              (if code.toNat ≥ 2 then some (byteAt q 1) else none) (natBytes 4 gateway.toNat) := by
            rcases bad with big' | none' | invalid
            · exact absurd big' big
            · exact absurd none' parsed
            · exact invalid
          have long : 20 ≤ q.length := by
            unfold quotedProtocol4 at parsed
            by_cases ok : 20 ≤ q.length ∧ byteAt q 0 / 16 = 4 ∧ 5 ≤ v4Ihl q ∧ v4Ihl q * 4 ≤ q.length
            · exact ok.1
            · simp only [ok, ite_false, not_true_eq_false] at parsed
          have dl : (destination4 q).length = 4 := by
            simp only [destination4, slice, List.length_take, List.length_drop]; omega
          by_cases known : s.routes.any (·.redirected false c.source (destination4 q)
              (if code.toNat ≥ 2 then some (byteAt q 1) else none)) = true
          · left
            intro onNet
            exact invalid ⟨known, fun _ => onNet, by simp [natBytes]⟩
          · right
            simp only [currentGateway4, message, addr4_destination, natBytes_addr4 _ dl, known,
              Bool.false_eq_true, ite_false]
            simp
  | user4 family kind =>
      right
      refine ⟨.toIcmpUser (icmp4Message c.bytes), .toIcmpUser _ rfl rfl rfl, Or.inl ?_⟩
      unfold Icmp4AllowedAction
      rcases kind with k | k
      · obtain ⟨code, id, sq, data, message⟩ : ∃ code id sq data,
            icmp4Message c.bytes = .echoReply code id sq data := by
            unfold icmp4Message; rw [k]; exact ⟨_, _, _, _, rfl⟩
        rw [message] at meaning ⊢
        exact ⟨own, same, meaning, Or.inl rfl⟩
      · obtain ⟨code, id, sq, o, rx, tx, message⟩ : ∃ code id sq o rx tx,
            icmp4Message c.bytes = .timestampReply code id sq o rx tx := by
            unfold icmp4Message; rw [k]; exact ⟨_, _, _, _, _, _, rfl⟩
        rw [message] at meaning ⊢
        exact ⟨own, same, meaning, rfl⟩
  | user6 family => rw [v4] at family; cases family
  | service4 family kind =>
      right
      refine ⟨.discard, .discard silent rfl rfl, Or.inl ?_⟩
      unfold Icmp4AllowedAction
      obtain ⟨type, code, body, message⟩ : ∃ type code body,
          icmp4Message c.bytes = .unknown type code body := by
        rcases kind with k | k <;>
          (unfold icmp4Message; rw [k]; exact ⟨_, _, _, rfl⟩)
      rw [message] at meaning ⊢
      exact ⟨own, same, meaning, rfl⟩
  | service6 family => rw [v4] at family; cases family
  | timestampDisabled family kind =>
      right
      refine ⟨.discard, .discard silent rfl rfl, Or.inl ?_⟩
      unfold Icmp4AllowedAction
      obtain ⟨code, id, sq, o, rx, tx, message⟩ : ∃ code id sq o rx tx,
          icmp4Message c.bytes = .timestamp code id sq o rx tx := by
            unfold icmp4Message; rw [kind]; exact ⟨_, _, _, _, _, _, rfl⟩
      rw [message] at meaning ⊢
      exact ⟨own, same, meaning, Or.inr ⟨rfl, Or.inl rfl⟩⟩

/-- The types RFC 792 and RFC 1122 do not define are read as unknown. -/
theorem icmp4Message_unknown (b : List UInt8)
    (h : byteAt b 0 ≠ 0 ∧ byteAt b 0 ≠ 3 ∧ byteAt b 0 ≠ 4 ∧ byteAt b 0 ≠ 5 ∧ byteAt b 0 ≠ 8 ∧
      byteAt b 0 ≠ 11 ∧ byteAt b 0 ≠ 12 ∧ byteAt b 0 ≠ 13 ∧ byteAt b 0 ≠ 14 ∧ byteAt b 0 ≠ 15 ∧
      byteAt b 0 ≠ 16) :
    icmp4Message b =
      .unknown (BitVec.ofNat 8 (byteAt b 0)) (BitVec.ofNat 8 (byteAt b 1)) (b.drop 4) := by
  unfold icmp4Message
  obtain ⟨t, ht⟩ : ∃ t, byteAt b 0 = t := ⟨_, rfl⟩
  simp only [ht] at h ⊢
  clear ht
  split <;> first | (exfalso; omega) | rfl

theorem icmp4Meaning_unknown (b : List UInt8) (long : 4 ≤ b.length)
    (h : byteAt b 0 ≠ 0 ∧ byteAt b 0 ≠ 3 ∧ byteAt b 0 ≠ 4 ∧ byteAt b 0 ≠ 5 ∧ byteAt b 0 ≠ 8 ∧
      byteAt b 0 ≠ 11 ∧ byteAt b 0 ≠ 12 ∧ byteAt b 0 ≠ 13 ∧ byteAt b 0 ≠ 14 ∧ byteAt b 0 ≠ 15 ∧
      byteAt b 0 ≠ 16) :
    icmp4Meaning b =
      some (.unknown (BitVec.ofNat 8 (byteAt b 0)) (BitVec.ofNat 8 (byteAt b 1)) (b.drop 4)) := by
  obtain ⟨h0, h3, h4, h5, h8, h11, h12, h13, h14, h15, h16⟩ := h
  unfold icmp4Meaning
  simp only [icmpType, icmpCode, icmp4MinLength]
  first
    | (simp [h0, h3, h4, h5, h8, h11, h12, h13, h14, h15, h16]; done)
    | (simp [h0, h3, h4, h5, h8, h11, h12, h13, h14, h15, h16]; omega)

/-- RFC 1122 3.2.2 and RFC 6633 8: a message the engine does not accept for
ICMP processing (`Dispatch4.icmpBad`) is one the protocol spec lets a host
discard: it is too short or fails its checksum (a mandatory reject), or it is
a Source Quench, an Information Request or Reply, or of unknown type, for all
of which `Icmp4AllowedAction` allows `discard`. -/
theorem icmpBad4_discard_allowed {c : Control} (v4 : c.ipv6 = false) (bad : ¬ ValidIcmp c) :
    (∃ e, Icmp4HasError c.bytes e ∧ e.mandatory = true) ∨
    c.bytes.length < 4 ∨
    (icmp4Meaning c.bytes = some (icmp4Message c.bytes) ∧
      match icmp4Message c.bytes with
      | .sourceQuench .. | .informationRequest .. | .informationReply .. | .unknown .. => True
      | _ => False) := by
  classical
  by_cases short : c.bytes.length < 4
  · exact Or.inr (Or.inl short)
  by_cases sum : ValidChecksum c
  · by_cases truncated : c.bytes.length < icmp4MinLength (icmpType c.bytes)
    · exact Or.inl ⟨.truncated, truncated, rfl⟩
    · right; right
      have kind : ¬ (8 ≤ c.bytes.length ∧
          ((icmpError4 (byteAt c.bytes 0) = true ∧ byteAt c.bytes 0 ≠ 4) ∨ byteAt c.bytes 0 = 0 ∨
            byteAt c.bytes 0 = 8 ∨
            ((byteAt c.bytes 0 = 13 ∨ byteAt c.bytes 0 = 14) ∧ 20 ≤ c.bytes.length) ∨
            ((byteAt c.bytes 0 = 17 ∨ byteAt c.bytes 0 = 18) ∧ 12 ≤ c.bytes.length))) := by
        intro ok
        exact bad ⟨sum, ok.1, by simpa only [v4, Bool.false_eq_true, ite_false] using ok.2⟩
      simp only [icmpError4, Bool.or_eq_true, beq_iff_eq] at kind
      simp only [icmpType, icmp4MinLength] at truncated
      by_cases known : byteAt c.bytes 0 = 0 ∨ byteAt c.bytes 0 = 3 ∨ byteAt c.bytes 0 = 4 ∨
          byteAt c.bytes 0 = 5 ∨ byteAt c.bytes 0 = 8 ∨ byteAt c.bytes 0 = 11 ∨
          byteAt c.bytes 0 = 12 ∨ byteAt c.bytes 0 = 13 ∨ byteAt c.bytes 0 = 14 ∨
          byteAt c.bytes 0 = 15 ∨ byteAt c.bytes 0 = 16
      · rcases known with k | k | k | k | k | k | k | k | k | k | k <;>
          first
            | (exfalso; simp [k] at kind truncated; done)
            | (exfalso; simp [k] at kind truncated; omega)
            | exact ⟨by
                unfold icmp4Meaning icmp4Message
                simp only [icmpType, icmpCode, icmp4MinLength]
                first | (simp [k]; done) | (simp [k] at truncated ⊢; omega), by
                unfold icmp4Message; rw [k]; exact trivial⟩
      · simp only [not_or] at known
        obtain ⟨h0, h3, h4, h5, h8, h11, h12, h13, h14, h15, h16⟩ := known
        have unknown := icmp4Message_unknown c.bytes
          ⟨h0, h3, h4, h5, h8, h11, h12, h13, h14, h15, h16⟩
        rw [unknown]
        exact ⟨icmp4Meaning_unknown c.bytes (by omega)
          ⟨h0, h3, h4, h5, h8, h11, h12, h13, h14, h15, h16⟩, trivial⟩
  · exact Or.inl ⟨.badChecksum, ⟨by omega, by
      simpa only [ValidChecksum, Control.checksumBytes, v4, Bool.false_eq_true, ite_false]
        using sum⟩, rfl⟩

/-! ## The IPv6 header chain of a quoted or offending packet

The engine finds the upper-layer header of an invoking packet with
`quotedUpper`; the protocol spec uses `chainUpperAt`. They are the same
walk. -/

theorem byteAt_drop (p : List UInt8) (n k : Nat) : byteAt (p.drop n) k = byteAt p (n + k) := by
  simp [byteAt, List.getElem?_drop]

theorem be16_drop (p : List UInt8) (n k : Nat) : be16 (p.drop n) k = be16 p (n + k) := by
  simp [FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat, List.range_succ, byteAt_drop,
    Nat.add_assoc]

theorem quotedUpper_chain : ∀ (fuel : Nat) (p : List UInt8) (nh pos : Nat),
    p.length - pos < 8 * fuel →
    quotedUpper fuel p nh pos = FictionetSpec.Ip.chainUpperAt nh pos (p.drop pos)
  | 0, p, nh, pos, h => absurd h (by omega)
  | fuel + 1, p, nh, pos, h => by
      have ih := quotedUpper_chain fuel p (byteAt p pos)
      rw [FictionetSpec.Ip.chainUpperAt]
      simp only [quotedUpper, FictionetSpec.Ip.nhNoNext, FictionetSpec.Ip.nhHopByHop,
        FictionetSpec.Ip.nhRouting, FictionetSpec.Ip.nhDestination, FictionetSpec.Ip.nhFragment,
        FictionetSpec.Ip.nhAuth, byteAt_drop, be16_drop, List.length_drop, List.drop_drop,
        FictionetSpec.Ip.extSize, Nat.add_zero]
      by_cases last : nh = 59 ∨ nh = 50
      · rcases last with rfl | rfl <;> simp
      by_cases fragment : nh = 44
      · subst fragment
        by_cases room : pos + 8 ≤ p.length
        · by_cases first : be16 p (pos + 2) / 8 = 0
          · have step := ih (pos + 8) (by omega)
            have here : ¬ p.length ≤ 1 + pos := by omega
            have whole : 8 ≤ p.length - pos := by omega
            simp [room, first, step, here, whole]
          · simp [first]
        · simp [room]
          omega
      by_cases auth : nh = 51
      · subst auth
        by_cases room : pos + 2 ≤ p.length
        · by_cases bad : 4 * (byteAt p (pos + 1) + 2) < 12 ∨ 4 * (byteAt p (pos + 1) + 2) % 8 ≠ 0
          · simp [room, bad]
            omega
          · by_cases fits : pos + 4 * (byteAt p (pos + 1) + 2) ≤ p.length
            · have step := ih (pos + 4 * (byteAt p (pos + 1) + 2)) (by omega)
              have here : ¬ p.length ≤ 1 + pos := by omega
              have sound : ¬ ((byteAt p (pos + 1) + 2) * 4 < 12 ∨
                  ¬ (byteAt p (pos + 1) + 2) * 4 % 8 = 0) := by omega
              have whole : (byteAt p (pos + 1) + 2) * 4 ≤ p.length - pos := by omega
              have same : pos + (byteAt p (pos + 1) + 2) * 4 =
                  pos + 4 * (byteAt p (pos + 1) + 2) := by omega
              simp [room, bad, fits, step, here, sound, whole, same]
            · simp [room, bad, fits]
              omega
        · simp [room]
          omega
      by_cases options : nh = 0 ∨ nh = 43 ∨ nh = 60
      · by_cases room : pos + 2 ≤ p.length
        · by_cases fits : pos + 8 * (byteAt p (pos + 1) + 1) ≤ p.length
          · have step := ih (pos + 8 * (byteAt p (pos + 1) + 1)) (by omega)
            have here : ¬ p.length ≤ 1 + pos := by omega
            have whole : 8 + 8 * byteAt p (pos + 1) ≤ p.length - pos := by omega
            have same : pos + (8 + 8 * byteAt p (pos + 1)) =
                pos + 8 * (byteAt p (pos + 1) + 1) := by omega
            rcases options with rfl | rfl | rfl <;> simp [room, fits, step, here, whole, same]
          · rcases options with rfl | rfl | rfl <;> simp [room, fits] <;> omega
        · rcases options with rfl | rfl | rfl <;> simp [room] <;> omega
      · simp only [not_or] at last options
        simp [last.1, last.2, fragment, auth, options.1, options.2.1, options.2.2]

/-- The protocol named by a header chain does not depend on where the walk is
said to start. -/
theorem quotedUpper_protocol : ∀ (fuel : Nat) (p : List UInt8) (nh pos start : Nat),
    p.length - pos < 8 * fuel →
    (quotedUpper fuel p nh pos).map Prod.fst =
      (FictionetSpec.Ip.chainUpperAt nh start (p.drop pos)).map Prod.fst
  | 0, p, nh, pos, start, h => absurd h (by omega)
  | fuel + 1, p, nh, pos, start, h => by
      have ih := quotedUpper_protocol fuel p (byteAt p pos)
      rw [FictionetSpec.Ip.chainUpperAt]
      simp only [quotedUpper, FictionetSpec.Ip.nhNoNext, FictionetSpec.Ip.nhHopByHop,
        FictionetSpec.Ip.nhRouting, FictionetSpec.Ip.nhDestination, FictionetSpec.Ip.nhFragment,
        FictionetSpec.Ip.nhAuth, byteAt_drop, be16_drop, List.length_drop, List.drop_drop,
        FictionetSpec.Ip.extSize, Nat.add_zero]
      by_cases last : nh = 59 ∨ nh = 50
      · rcases last with rfl | rfl <;> simp
      by_cases fragment : nh = 44
      · subst fragment
        by_cases room : pos + 8 ≤ p.length
        · by_cases first : be16 p (pos + 2) / 8 = 0
          · have step := ih (pos + 8) (start + 8) (by omega)
            have here : ¬ p.length ≤ 1 + pos := by omega
            have whole : 8 ≤ p.length - pos := by omega
            simp [room, first, step, here, whole]
          · simp [first]
        · simp [room]
          omega
      by_cases auth : nh = 51
      · subst auth
        by_cases room : pos + 2 ≤ p.length
        · by_cases bad : 4 * (byteAt p (pos + 1) + 2) < 12 ∨ 4 * (byteAt p (pos + 1) + 2) % 8 ≠ 0
          · simp [room, bad]
            omega
          · by_cases fits : pos + 4 * (byteAt p (pos + 1) + 2) ≤ p.length
            · have step := ih (pos + 4 * (byteAt p (pos + 1) + 2))
                (start + (byteAt p (pos + 1) + 2) * 4) (by omega)
              have here : ¬ p.length ≤ 1 + pos := by omega
              have sound : ¬ ((byteAt p (pos + 1) + 2) * 4 < 12 ∨
                  ¬ (byteAt p (pos + 1) + 2) * 4 % 8 = 0) := by omega
              have whole : (byteAt p (pos + 1) + 2) * 4 ≤ p.length - pos := by omega
              have same : pos + (byteAt p (pos + 1) + 2) * 4 =
                  pos + 4 * (byteAt p (pos + 1) + 2) := by omega
              simp [room, bad, fits, step, here, sound, whole, same]
            · simp [room, bad, fits]
              omega
        · simp [room]
          omega
      by_cases options : nh = 0 ∨ nh = 43 ∨ nh = 60
      · by_cases room : pos + 2 ≤ p.length
        · by_cases fits : pos + 8 * (byteAt p (pos + 1) + 1) ≤ p.length
          · have step := ih (pos + 8 * (byteAt p (pos + 1) + 1))
              (start + (8 + 8 * byteAt p (pos + 1))) (by omega)
            have here : ¬ p.length ≤ 1 + pos := by omega
            have whole : 8 + 8 * byteAt p (pos + 1) ≤ p.length - pos := by omega
            have same : pos + (8 + 8 * byteAt p (pos + 1)) =
                pos + 8 * (byteAt p (pos + 1) + 1) := by omega
            rcases options with rfl | rfl | rfl <;> simp [room, fits, step, here, whole, same]
          · rcases options with rfl | rfl | rfl <;> simp [room, fits] <;> omega
        · rcases options with rfl | rfl | rfl <;> simp [room] <;> omega
      · simp only [not_or] at last options
        simp [last.1, last.2, fragment, auth, options.1, options.2.1, options.2.2]

open FictionetSpec.Ip (Icmp6Action Icmp6AllowedAction icmp6Meaning invokingProtocol Ipv6Config)

/-- RFC 4443 2.4(d): the upper-layer protocol the engine reads from a quoted
packet is the one the protocol spec reads. -/
theorem invokingProtocol_eq (q : List UInt8) :
    invokingProtocol q = (quotedProtocol6 q).map Prod.fst := by
  unfold invokingProtocol quotedProtocol6
  by_cases ok : 40 ≤ q.length ∧ byteAt q 0 / 16 = 6
  · have cond : ¬ (q.length < 40 ∨ FictionetSpec.Ip.v6Version q ≠ 6) := by
      simp only [FictionetSpec.Ip.v6Version]; omega
    simp only [cond, ok, and_self, ite_true, ite_false, FictionetSpec.Ip.chainUpper,
      FictionetSpec.Ip.v6NextHeader]
    exact (quotedUpper_protocol q.length q (byteAt q 6) 40 0 (by omega)).symm
  · have cond : q.length < 40 ∨ FictionetSpec.Ip.v6Version q ≠ 6 := by
      simp only [FictionetSpec.Ip.v6Version]; omega
    simp only [cond, ok, ite_true, ite_false, Option.map_none]

/-! ## Received ICMPv6 messages (RFC 4443 2.4, 3, 4) -/

theorem icmp6Message_other (b : List UInt8)
    (h : byteAt b 0 ≠ 1 ∧ byteAt b 0 ≠ 2 ∧ byteAt b 0 ≠ 3 ∧ byteAt b 0 ≠ 4 ∧ byteAt b 0 ≠ 128 ∧
      byteAt b 0 ≠ 129) :
    icmp6Message b =
      if byteAt b 0 < 128 then
        .otherError (BitVec.ofNat 8 (byteAt b 0)) (BitVec.ofNat 8 (byteAt b 1)) (b.drop 4)
      else .otherInformational (BitVec.ofNat 8 (byteAt b 0)) (BitVec.ofNat 8 (byteAt b 1))
        (b.drop 4) := by
  unfold icmp6Message
  obtain ⟨t, ht⟩ : ∃ t, byteAt b 0 = t := ⟨_, rfl⟩
  simp only [ht] at h ⊢
  clear ht
  split <;> first | (exfalso; omega) | rfl

/-- A message the engine accepted for ICMPv6 processing has the protocol
spec's meaning, and the engine reads exactly that. -/
theorem icmp6Meaning_of_length (m : List UInt8) (long : 8 ≤ m.length) :
    icmp6Meaning m = some (icmp6Message m) := by
  by_cases known : byteAt m 0 = 1 ∨ byteAt m 0 = 2 ∨ byteAt m 0 = 3 ∨ byteAt m 0 = 4 ∨
      byteAt m 0 = 128 ∨ byteAt m 0 = 129
  · unfold icmp6Meaning icmp6Message
    simp only [icmpType, icmpCode, FictionetSpec.Ip.icmp6IsKnown]
    rcases known with k | k | k | k | k | k <;>
      first | (simp [k]; done) | (simp [k]; omega)
  · simp only [not_or] at known
    obtain ⟨h1, h2, h3, h4, h128, h129⟩ := known
    rw [icmp6Message_other m ⟨h1, h2, h3, h4, h128, h129⟩]
    unfold icmp6Meaning
    simp only [icmpType, icmpCode, FictionetSpec.Ip.icmp6IsKnown]
    first
      | (simp [h1, h2, h3, h4, h128, h129]; done)
      | (simp [h1, h2, h3, h4, h128, h129]; omega)
      | (simp [h1, h2, h3, h4, h128, h129]; exact ⟨by omega, by
          by_cases lt : byteAt m 0 < 128 <;> simp [lt]⟩)

/-- What one `IcmpEffect` of the engine is, as an ICMPv6 action of the
protocol spec. Path MTU bookkeeping and its notices (RFC 8201) are beside the
action. -/
inductive Shows6 (c : Control) (effect : IcmpEffect) : Icmp6Action → Prop where
  | discard
      (silent : ∀ o ∈ effect.output, ∃ v src dst tos mtu, o = .pathMtuChanged v src dst tos mtu)
      (noReply : effect.outgoing = []) : Shows6 c effect .discard
  | toUpperLayer (e : TransportError) (x : Icmp6Message)
      (delivered : Output.transportError e ∈ effect.output)
      (whole : e.control = c) (message : e.message = .v6 x)
      (quote : e.originalHeader ++ e.quoted = errorQuote c)
      (noReply : effect.outgoing = []) : Shows6 c effect (.toUpperLayer e.protocol x)
  | toIcmpUser (x : Icmp6Message) (delivered : effect.output = [.icmpUser c (.v6 x)])
      (noReply : effect.outgoing = []) : Shows6 c effect (.toIcmpUser x)
  | toTypeHandler (x : Icmp6Message) (delivered : effect.output = [.icmp c])
      (noReply : effect.outgoing = []) : Shows6 c effect (.toTypeHandler x)

/-- The informational types another protocol at this node defines: Multicast
Listener Discovery (130, 131, 132, 143; RFC 2710, RFC 3810), which the engine
hands on whole, and Neighbor Discovery (133-137; RFC 4861), which
`Dispatch6.neighbor` hands on before ICMP processing. -/
def recognizes6 (t : Nat) : Bool :=
  t == 130 || t == 131 || t == 132 || t == 143 || (decide (133 ≤ t) && decide (t ≤ 137))

/-- The engine drops this Packet Too Big without telling the transport: Path
MTU Discovery is on and the message reports less than the IPv6 minimum MTU or
quotes no packet this node sent (RFC 8201 4). -/
def UnvalidatedTooBig (cfg : Config) (s : Machine) (c : Control) : Prop :=
  byteAt c.bytes 0 = 2 ∧ cfg.discover6 = true ∧
    (be32 c.bytes 4 < 1280 ∨ s.sent.any (quoteMatches true (errorQuote c)) = false)

theorem reportReceived6_dropped (cfg : Config) (s : Machine) (c : Control) (v6 : c.ipv6 = true)
    (dropped : UnvalidatedTooBig cfg s c) : reportReceived cfg s c = {} := by
  obtain ⟨two, on, bad⟩ := dropped
  have cond : (c.ipv6 && cfg.discover6 && byteAt c.bytes 0 == 2 &&
      (decide (be32 c.bytes 4 < 1280) || !s.sent.any (quoteMatches true (errorQuote c)))) =
      true := by
    rcases bad with low | unmatched
    · simp [v6, on, two, low]
    · simp [v6, on, two, unmatched]
  simp only [reportReceived, cond, ite_true]

theorem reportReceived6_output (cfg : Config) (s : Machine) (c : Control) (v6 : c.ipv6 = true)
    (kept : ¬ UnvalidatedTooBig cfg s c)
    (o : Output) (member : o ∈ (reportReceived cfg s c).output) :
    (∃ v src dst tos mtu, o = .pathMtuChanged v src dst tos mtu) ∨
    ∃ p position, quotedProtocol6 (errorQuote c) = some (p, position) ∧
      o = .transportError ⟨c, p, (errorQuote c).take position, (errorQuote c).drop position,
        .v6 (icmp6Message c.bytes)⟩ := by
  have cond : (cfg.discover6 && byteAt c.bytes 0 == 2 &&
      (decide (be32 c.bytes 4 < 1280) || !s.sent.any (quoteMatches true (errorQuote c)))) =
      false := by
    refine Bool.eq_false_iff.mpr fun all => ?_
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      Bool.not_eq_true'] at all
    exact kept ⟨all.1.2, all.1.1, all.2⟩
  simp only [reportReceived, v6, Bool.true_and, cond, Bool.false_eq_true, ite_false,
    ite_true, List.mem_append, List.mem_map] at member
  rcases member with ⟨e, _, rfl⟩ | member
  · exact Or.inl ⟨_, _, _, _, _, rfl⟩
  · right
    cases parsed : quotedProtocol6 (errorQuote c) with
    | none => rw [parsed] at member; exact absurd member List.not_mem_nil
    | some found =>
        rw [parsed] at member
        obtain ⟨p, position⟩ := found
        simp only [List.mem_singleton] at member
        exact ⟨p, position, rfl, member⟩

theorem reportReceived6_delivers (cfg : Config) (s : Machine) (c : Control) (v6 : c.ipv6 = true)
    (kept : ¬ UnvalidatedTooBig cfg s c)
    (p position : Nat) (parsed : quotedProtocol6 (errorQuote c) = some (p, position)) :
    Output.transportError ⟨c, p, (errorQuote c).take position, (errorQuote c).drop position,
      .v6 (icmp6Message c.bytes)⟩ ∈ (reportReceived cfg s c).output := by
  have cond : (cfg.discover6 && byteAt c.bytes 0 == 2 &&
      (decide (be32 c.bytes 4 < 1280) || !s.sent.any (quoteMatches true (errorQuote c)))) =
      false := by
    refine Bool.eq_false_iff.mpr fun all => ?_
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      Bool.not_eq_true'] at all
    exact kept ⟨all.1.2, all.1.1, all.2⟩
  simp only [reportReceived, v6, Bool.true_and, cond, Bool.false_eq_true, ite_false,
    ite_true, List.mem_append, parsed, List.mem_singleton, or_true]

theorem recognizes6_error (t : Nat) (lt : t < 128) :
    recognizes6 (BitVec.ofNat 8 t).toNat = false := by
  have same : (BitVec.ofNat 8 t).toNat = t := by simp only [BitVec.toNat_ofNat]; omega
  rw [same]
  simp only [recognizes6, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  omega

/-- RFC 4443 2.4(a), 2.4(d), 3.1-3.4: a received ICMPv6 error goes to the
upper-layer protocol the invoking packet names, and is dropped when none can
be read. -/
theorem error6_allowed {cfg : Config} {c : Control} (long : 8 ≤ c.bytes.length)
    (kind : byteAt c.bytes 0 < 128) (cfg6 : Ipv6Config) (act : Icmp6Action)
    (rule : match invokingProtocol (errorQuote c) with
      | some p => act = .toUpperLayer p (icmp6Message c.bytes)
      | none => act = .discard) :
    FictionetSpec.Ip.Icmp6MessageAction cfg6 recognizes6 (nodeAddresses cfg) (addr6 c.source)
      (addr6 c.destination) c.bytes (icmp6Message c.bytes) act := by
  have meaning := icmp6Meaning_of_length c.bytes long
  unfold FictionetSpec.Ip.Icmp6MessageAction
  by_cases k1 : byteAt c.bytes 0 = 1
  · obtain ⟨code, message⟩ : ∃ code,
        icmp6Message c.bytes = .destinationUnreachable code (errorQuote c) := by
      unfold icmp6Message; rw [k1]; exact ⟨_, rfl⟩
    rw [message] at rule meaning ⊢
    exact ⟨meaning, rule⟩
  by_cases k2 : byteAt c.bytes 0 = 2
  · obtain ⟨mtu, message⟩ : ∃ mtu, icmp6Message c.bytes = .packetTooBig mtu (errorQuote c) := by
      unfold icmp6Message; rw [k2]; exact ⟨_, rfl⟩
    rw [message] at rule meaning ⊢
    exact ⟨meaning, rule⟩
  by_cases k3 : byteAt c.bytes 0 = 3
  · obtain ⟨code, message⟩ : ∃ code, icmp6Message c.bytes = .timeExceeded code (errorQuote c) := by
      unfold icmp6Message; rw [k3]; exact ⟨_, rfl⟩
    rw [message] at rule meaning ⊢
    exact ⟨meaning, rule⟩
  by_cases k4 : byteAt c.bytes 0 = 4
  · obtain ⟨code, pointer, message⟩ : ∃ code pointer,
        icmp6Message c.bytes = .parameterProblem code pointer (errorQuote c) := by
      unfold icmp6Message; rw [k4]; exact ⟨_, _, rfl⟩
    rw [message] at rule meaning ⊢
    exact ⟨meaning, rule⟩
  have message := icmp6Message_other c.bytes ⟨k1, k2, k3, k4, by omega, by omega⟩
  simp only [kind, ite_true] at message
  rw [message] at rule meaning ⊢
  have quote : (c.bytes.drop 4).drop 4 = errorQuote c := by
    simp only [errorQuote, List.drop_drop]
  simp only [recognizes6_error _ kind, Bool.false_eq_true, ite_false, quote]
  exact ⟨meaning, rule⟩

theorem unspecified_addr6 (a : List UInt8) (h : a.length = 16) (zero : unspecified6 a = true) :
    (addr6 a).toNat = 0 := by
  match a, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
    simp only [unspecified6, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      beq_iff_eq] at zero
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := zero
    decide

/-- RFC 4443 2.4, 3 and 4: what the engine does with a received ICMPv6
message, other than answering an Echo Request, is an action the protocol
spec's `Icmp6AllowedAction` allows: errors go to the upper layer the invoking
packet names, an Echo Reply to the ICMPv6 user, Multicast Listener Discovery
messages to their protocol, and an Echo Request from the unspecified address
is dropped. A Packet Too Big the engine's Path MTU Discovery refuses
(`UnvalidatedTooBig`, RFC 8201 4) is dropped under the contract's clause for
it; `refused` is that verdict. The Echo case names
the reply the engine queues and its source rule. The message came in a packet
the engine accepted, so its source is not the loopback address
(`Addressed6`). -/
theorem icmp6_action_allowed {cfg : Config} {s : Machine} {c : Control} {effect : IcmpEffect}
    (v6 : c.ipv6 = true) (valid : ValidIcmp c) (sourceLength : c.source.length = 16)
    (notLoop : loopback6 c.source = false) (h : IcmpAction cfg s c effect) (cfg6 : Ipv6Config)
    (refused : Bool) (verdict : refused = true ↔ UnvalidatedTooBig cfg s c) :
    (∃ code id sq data source, icmp6Message c.bytes = .echoRequest code id sq data ∧
      EchoSource6 cfg c source ∧ unspecified6 c.source = false ∧
      effect = { outgoing := [echoReply6 s c source id sq data] }) ∨
    ∃ act, Shows6 c effect act ∧
      Icmp6AllowedAction cfg6 recognizes6 refused (nodeAddresses cfg) (addr6 c.source)
        (addr6 c.destination) c.bytes (icmp6Message c.bytes) act := by
  have long := valid.2.1
  have meaning := icmp6Meaning_of_length c.bytes long
  have silent : ∀ o ∈ ({} : IcmpEffect).output,
      ∃ v src dst tos mtu, o = Output.pathMtuChanged v src dst tos mtu :=
    fun o member => absurd member List.not_mem_nil
  cases h with
  | echo4 code id sq data source family => rw [v6] at family; cases family
  | echo4Group code id sq data family => rw [v6] at family; cases family
  | echo6 code id sq data source family message sourceValid replyable =>
      left
      exact ⟨code, id, sq, data, source, message, sourceValid, replyable.1, rfl⟩
  | echo4NoDestination code id sq data family => rw [v6] at family; cases family
  | echo6NoDestination code id sq data family message invalid =>
      right
      refine ⟨.discard, .discard silent rfl, Or.inl ?_⟩
      have zero : (addr6 c.source).toNat = FictionetSpec.Ip.v6Unspecified := by
        rcases invalid with zero | loop
        · exact unspecified_addr6 c.source sourceLength zero
        · rw [notLoop] at loop; cases loop
      unfold FictionetSpec.Ip.Icmp6MessageAction
      rw [message] at meaning ⊢
      exact ⟨meaning, Or.inr ⟨rfl, Or.inr (Or.inr zero)⟩⟩
  | error4 family => rw [v6] at family; cases family
  | error6 family kind =>
      right
      classical
      by_cases dropped : UnvalidatedTooBig cfg s c
      · rw [reportReceived6_dropped cfg s c v6 dropped]
        obtain ⟨mtu, message⟩ : ∃ mtu,
            icmp6Message c.bytes = .packetTooBig mtu (errorQuote c) := by
          unfold icmp6Message; rw [dropped.1]; exact ⟨_, rfl⟩
        exact ⟨.discard, .discard silent rfl,
          Or.inr ⟨verdict.mpr dropped, meaning, ⟨mtu, _, message⟩, rfl⟩⟩
      cases parsed : quotedProtocol6 (errorQuote c) with
      | none =>
          refine ⟨.discard, .discard ?_ (reportReceived_outgoing cfg s c), Or.inl ?_⟩
          · intro o member
            rcases reportReceived6_output cfg s c v6 dropped o member with
              notice | ⟨p, position, found, _⟩
            · exact notice
            · rw [parsed] at found; cases found
          · exact error6_allowed long kind cfg6 _
              (by rw [invokingProtocol_eq, parsed]; rfl)
      | some found =>
          obtain ⟨p, position⟩ := found
          refine ⟨.toUpperLayer p (icmp6Message c.bytes),
            Shows6.toUpperLayer ⟨c, p, (errorQuote c).take position, (errorQuote c).drop position,
              .v6 (icmp6Message c.bytes)⟩ (icmp6Message c.bytes)
              (reportReceived6_delivers cfg s c v6 dropped p position parsed) rfl rfl
              (List.take_append_drop _ _) (reportReceived_outgoing cfg s c), Or.inl ?_⟩
          exact error6_allowed long kind cfg6 _
            (by rw [invokingProtocol_eq, parsed]; rfl)
  | redirect4 code gateway q family => rw [v6] at family; cases family
  | redirect4Bad code gateway q family => rw [v6] at family; cases family
  | user4 family => rw [v6] at family; cases family
  | user6 family kind =>
      right
      refine ⟨.toIcmpUser (icmp6Message c.bytes), .toIcmpUser _ rfl rfl, Or.inl ?_⟩
      obtain ⟨code, id, sq, data, message⟩ : ∃ code id sq data,
          icmp6Message c.bytes = .echoReply code id sq data := by
        unfold icmp6Message; rw [kind]; exact ⟨_, _, _, _, rfl⟩
      unfold FictionetSpec.Ip.Icmp6MessageAction
      rw [message] at meaning ⊢
      exact ⟨meaning, rfl⟩
  | service4 family => rw [v6] at family; cases family
  | service6 family kind =>
      right
      refine ⟨.toTypeHandler (icmp6Message c.bytes), .toTypeHandler _ rfl rfl, Or.inl ?_⟩
      have other := icmp6Message_other c.bytes (by omega)
      have high : ¬ byteAt c.bytes 0 < 128 := by omega
      simp only [high, ite_false] at other
      have known : recognizes6 (BitVec.ofNat 8 (byteAt c.bytes 0)).toNat = true := by
        rcases kind with k | k | k | k <;> rw [k] <;> decide
      unfold FictionetSpec.Ip.Icmp6MessageAction
      rw [other] at meaning ⊢
      simp only [known, ite_true]
      exact ⟨meaning, trivial⟩
  | timestampDisabled family => rw [v6] at family; cases family

/-- RFC 4443 2.2 and 4.2: the source of the engine's Echo Reply is the one the
protocol spec's `Icmp6EchoReplyFor` requires. For a request to a multicast or
anycast address it is one of the node's own unicast addresses that is not
anycast, multicast or unspecified; otherwise it is the request's destination.
The reply goes to the request's source and returns its identifier, sequence
number and data unchanged, with code zero. -/
theorem echo6_reply {cfg : Config} {s : Machine} {c : Control} {source : List UInt8}
    (id sq : BitVec 16) (data : List UInt8)
    (destinationLength : c.destination.length = 16) (chosen : EchoSource6 cfg c source) :
    let reply := echoReply6 s c source id sq data
    reply.destination = c.source ∧ reply.source = source ∧
    reply.message = .v6 (.echoReply 0 id sq data) ∧
    ((FictionetSpec.Ip.v6IsMulticast (addr6 c.destination).toNat = true ∨
        (nodeAddresses cfg).ownAnycast (addr6 c.destination)) →
      (nodeAddresses cfg).ownUnicastOnIface (addr6 source) ∧
      (nodeAddresses cfg).ownUnicast (addr6 source) ∧
      ¬ (nodeAddresses cfg).ownAnycast (addr6 source) ∧
      (addr6 source).toNat ≠ 0 ∧ FictionetSpec.Ip.v6IsMulticast (addr6 source).toNat = false) ∧
    (¬ (FictionetSpec.Ip.v6IsMulticast (addr6 c.destination).toNat = true ∨
        (nodeAddresses cfg).ownAnycast (addr6 c.destination)) →
      addr6 source = addr6 c.destination) := by
  have dround := natBytes_addr6 c.destination destinationLength
  obtain ⟨dhead, _⟩ := addr6_head c.destination destinationLength
  have group : (FictionetSpec.Ip.v6IsMulticast (addr6 c.destination).toNat = true ∨
      (nodeAddresses cfg).ownAnycast (addr6 c.destination)) ↔
      (multicast6 c.destination || cfg.anycast6 c.destination) = true := by
    have any : (nodeAddresses cfg).ownAnycast (addr6 c.destination) ↔
        cfg.anycast6 c.destination = true := by
      show cfg.anycast6 (natBytes 16 (addr6 c.destination).toNat) = true ↔ _
      rw [dround]
    have high : (addr6 c.destination).toNat / 2 ^ 120 = 255 ↔ byteAt c.destination 0 = 255 := by
      omega
    simp only [FictionetSpec.Ip.v6IsMulticast, decide_eq_true_eq, any, multicast6,
      Bool.or_eq_true, beq_iff_eq, high]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro special
    have special' := group.mp special
    simp only [EchoSource6, special', ite_true] at chosen
    obtain ⟨sl, own, notGroup, notAny, specified, _⟩ := chosen
    have sround := natBytes_addr6 source sl
    obtain ⟨shead, _⟩ := addr6_head source sl
    simp only [multicast6, beq_eq_false_iff_ne, ne_eq] at notGroup
    have mine : cfg.own6 (natBytes 16 (addr6 source).toNat) = true := by rw [sround]; exact own
    refine ⟨mine, mine, ?_, ?_, ?_⟩
    · show ¬ cfg.anycast6 (natBytes 16 (addr6 source).toNat) = true
      rw [sround, notAny]; simp
    · intro zero
      have bytes : source = List.replicate 16 0 := by rw [← sround, zero]; decide
      rw [bytes] at specified; exact absurd specified (by decide)
    · simp only [FictionetSpec.Ip.v6IsMulticast, decide_eq_false_iff_not]; omega
  · intro ordinary
    have ordinary' : ¬ (multicast6 c.destination || cfg.anycast6 c.destination) = true :=
      fun h => ordinary (group.mpr h)
    simp only [EchoSource6, ordinary'] at chosen
    rw [chosen]

/-! ## Originating ICMPv6 errors (RFC 4443 2.4(e)) -/

open FictionetSpec.Ip (Icmp6ErrorForbidden Ipv6Arrival v6PayloadLength)

theorem byteAt_lt (b : List UInt8) (i : Nat) : byteAt b i < 256 := by
  unfold FictionetSpec.Ip.byteAt
  cases b[i]? with
  | none => simp
  | some x => simpa using x.toNat_lt

theorem byteAt_take (p : List UInt8) (n k : Nat) (h : k < n) :
    byteAt (p.take n) k = byteAt p k := by
  simp [byteAt, h]

theorem beNat_slice16 (p : List UInt8) (off : Nat) :
    FictionetSpec.Ip.beNat (slice p off 16) 0 16 = FictionetSpec.Ip.beNat p off 16 := by
  simp [FictionetSpec.Ip.beNat, List.range_succ, byteAt, slice, List.getElem?_take,
    List.getElem?_drop]

theorem beNat16_lt (p : List UInt8) (off : Nat) : FictionetSpec.Ip.beNat p off 16 < 2 ^ 128 := by
  have b0 := byteAt_lt p off; have b1 := byteAt_lt p (off + 1); have b2 := byteAt_lt p (off + 2)
  have b3 := byteAt_lt p (off + 3); have b4 := byteAt_lt p (off + 4)
  have b5 := byteAt_lt p (off + 5); have b6 := byteAt_lt p (off + 6)
  have b7 := byteAt_lt p (off + 7); have b8 := byteAt_lt p (off + 8)
  have b9 := byteAt_lt p (off + 9); have b10 := byteAt_lt p (off + 10)
  have b11 := byteAt_lt p (off + 11); have b12 := byteAt_lt p (off + 12)
  have b13 := byteAt_lt p (off + 13); have b14 := byteAt_lt p (off + 14)
  have b15 := byteAt_lt p (off + 15)
  simp only [FictionetSpec.Ip.beNat, List.range_succ, List.range_zero, List.foldl_cons,
    List.foldl_nil, List.nil_append, List.cons_append, Nat.add_zero, Nat.zero_mul, Nat.zero_add,
    Nat.reducePow]
  omega

theorem v6Dst_addr6 (p : List UInt8) :
    FictionetSpec.Ip.v6Dst p = (addr6 (destination6 p)).toNat := by
  simp only [addr6, destination6, beNat_slice16, BitVec.toNat_ofNat, FictionetSpec.Ip.v6Dst]
  exact (Nat.mod_eq_of_lt (beNat16_lt p 24)).symm

theorem v6Src_addr6 (p : List UInt8) :
    FictionetSpec.Ip.v6Src p = (addr6 (source6 p)).toNat := by
  simp only [addr6, source6, beNat_slice16, BitVec.toNat_ofNat, FictionetSpec.Ip.v6Src]
  exact (Nat.mod_eq_of_lt (beNat16_lt p 8)).symm

theorem take_destination6 (p : List UInt8) (limit : Nat) (h : 40 ≤ limit) :
    destination6 (p.take limit) = destination6 p := by
  simp only [destination6, slice, List.drop_take, List.take_take]
  congr 1
  omega

theorem take_source6 (p : List UInt8) (limit : Nat) (h : 40 ≤ limit) :
    source6 (p.take limit) = source6 p := by
  simp only [source6, slice, List.drop_take, List.take_take]
  congr 1
  omega

/-- How a received packet looks to the ICMPv6 error rules: the declared
packet, or the received bytes while diagnosing a missing Jumbo field; its
link-group arrival flag; and whether its source is a known anycast address. -/
def arrival6 (cfg : Config) (p : List UInt8) (linkMulticast : Bool) : Ipv6Arrival :=
  ⟨p.take (errorLimit6 p (40 + payloadLength6 p)), linkMulticast, false, cfg.anycast6 (source6 p)⟩

/-- RFC 4443 2.4(e): "An ICMPv6 error message MUST NOT be originated as a
result of receiving" an ICMPv6 error or Redirect, a packet to a multicast
address or sent as a link-layer multicast or broadcast (with the Packet Too
Big and Parameter Problem code 2 exceptions), or a packet whose source does
not identify a single node. Whenever the engine's `mayReport6` allows an
error about a packet it accepted, the protocol spec's `Icmp6ErrorForbidden`
does not forbid it. The packet carries its length in the Payload Length field
(not a jumbogram, RFC 2675). -/
theorem mayReport6_not_forbidden (cfg : Config) (p : List UInt8) (lm exempt : Bool)
    (ok : WellFormed6 p) (addressed : Addressed6 cfg p) (ordinary : v6PayloadLength p ≠ 0)
    (may : mayReport6 cfg p (40 + payloadLength6 p) lm exempt = true) :
    ¬ Icmp6ErrorForbidden (arrival6 cfg p lm) exempt := by
  obtain ⟨long, _, fits⟩ := ok
  obtain ⟨_, _, _, _, scope⟩ := addressed
  have limit : payloadLength6 p = v6PayloadLength p := by
    simp [payloadLength6, FictionetSpec.Ip.v6PacketPayloadLength, ordinary]
  rw [limit] at may fits
  have dl : (destination6 p).length = 16 := by
    simp only [destination6, slice, List.length_take, List.length_drop]; omega
  have sl : (source6 p).length = 16 := by
    simp only [source6, slice, List.length_take, List.length_drop]; omega
  obtain ⟨dhead, dsecond⟩ := addr6_head (destination6 p) dl
  obtain ⟨shead, _⟩ := addr6_head (source6 p) sl
  have sround := natBytes_addr6 (source6 p) sl
  simp only [mayReport6, errorLimit6, ordinary, false_and, ite_false,
    Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at may
  obtain ⟨⟨⟨⟨notError, link⟩, specified⟩, notGroup⟩, notAny⟩ := may
  simp only [multicast6, beq_eq_false_iff_ne, ne_eq] at notGroup
  simp only [scopeZero6, multicast6, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at scope
  simp only [multicast6, beq_eq_false_iff_ne, ne_eq] at link
  have taken : (p.take (40 + v6PayloadLength p)).length = 40 + v6PayloadLength p := by
    simp only [List.length_take]; omega
  intro forbidden
  simp only [Icmp6ErrorForbidden, arrival6, errorLimit6, ordinary, false_and, ite_false,
    limit, v6Dst_addr6, v6Src_addr6,
    take_destination6 p _ (Nat.le_add_right 40 _), take_source6 p _ (Nat.le_add_right 40 _),
    FictionetSpec.Ip.v6IsMulticast, FictionetSpec.Ip.v6MulticastScope, decide_eq_true_eq,
    Bool.false_eq_true, or_false] at forbidden
  rcases forbidden with carries | ⟨group, zero⟩ | ⟨plain, group | sent⟩ | zero | group | anycast
  · obtain ⟨off, chain, _, inside, kind⟩ := carries
    rw [taken] at inside
    have next : FictionetSpec.Ip.v6NextHeader (p.take (40 + v6PayloadLength p)) = byteAt p 6 := by
      simp only [FictionetSpec.Ip.v6NextHeader]; exact byteAt_take p _ 6 (by omega)
    have length : FictionetSpec.Ip.v6PacketPayloadLength (p.take (40 + v6PayloadLength p)) =
        v6PayloadLength p := by
      have same : v6PayloadLength (p.take (40 + v6PayloadLength p)) = v6PayloadLength p := by
        simp only [FictionetSpec.Ip.v6PayloadLength, FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat,
          List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.nil_append,
          List.cons_append, Nat.add_zero]
        rw [byteAt_take p _ 4 (by omega), byteAt_take p _ (4 + 1) (by omega)]
      simp only [FictionetSpec.Ip.v6PacketPayloadLength, same, ordinary, ite_false]
    have payload : FictionetSpec.Ip.v6Payload (p.take (40 + v6PayloadLength p)) =
        (p.take (40 + v6PayloadLength p)).drop 40 := by
      simp only [FictionetSpec.Ip.v6Payload, length, slice]
      exact List.take_of_length_le (by simp only [List.length_drop, taken]; omega)
    rw [next, payload] at chain
    have walk := quotedUpper_chain (40 + v6PayloadLength p) (p.take (40 + v6PayloadLength p))
      (byteAt p 6) 40 (by rw [taken]; omega)
    rw [byteAt_take p _ off inside] at kind
    simp only [icmpErrorPacket, walk, chain, FictionetSpec.Ip.nhIcmpv6] at notError
    simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at notError
    omega
  · omega
  · rcases link with exempt' | ⟨plainDst, plainLink⟩
    · rw [exempt'] at plain; cases plain
    · omega
  · rcases link with exempt' | ⟨plainDst, plainLink⟩
    · rw [exempt'] at plain; cases plain
    · rw [plainLink] at sent; cases sent
  · have bytes : source6 p = List.replicate 16 0 := by rw [← sround, zero]; decide
    rw [bytes] at specified; exact absurd specified (by decide)
  · omega
  · rw [notAny] at anycast; cases anycast

/-! ## The Echo Reply and the received datagram (RFC 792; RFC 1122 3.2.2.6) -/
/-- RFC 1122 3.2.2.6: the engine's Echo Reply has the specific-destination
address as its source, returns the identifier and sequence number with code
zero, and may be fragmented. "Data received in an ICMP Echo Request MUST be
entirely included in the resulting Echo Reply. However, if sending the Echo
Reply requires intentional fragmentation that is not implemented, the
datagram MUST be truncated to maximum transmission size": this engine
fragments its ICMPv4 output, so the data is whole whenever header, ICMP
header and data fit one IPv4 datagram (65535 octets, RFC 791 3.1), and
otherwise it is a prefix that fills the datagram to exactly 65535 octets.
Without a source route in the request the reply goes to the request's
source. These are the clauses of the protocol spec's `EchoReplyFor` with
send limit 65535 on the reply before it is encoded and fragmented. -/
theorem echo4_reply (cfg : Config) (s : Machine) (c : Control) (specific : List UInt8)
    (id sq : BitVec 16) (data : List UInt8) :
    let reply := echoReply4 cfg s c specific id sq data
    let header := 20 + 4 * ((reply.options.length + 3) / 4)
    reply.source = specific ∧ reply.fragment = true ∧ reply.hopLimit = s.ttl ∧
    ((options4 c.header).find? sourceRoute = none → reply.destination = c.source) ∧
    ∃ kept, reply.message = .v4 (.echoReply 0 id sq kept) ∧
      (header + 8 + data.length ≤ 65535 → kept = data) ∧
      (¬ header + 8 + data.length ≤ 65535 →
        kept <+: data ∧ (header + 8 ≤ 65535 → header + 8 + kept.length = 65535)) := by
  refine ⟨rfl, rfl, rfl, fun none => by simp [echoReply4, returnRoute4, none], _, rfl, ?_, ?_⟩
  · intro fits
    exact List.take_of_length_le (by
      simp only [echoReply4] at fits ⊢
      omega)
  · intro large
    refine ⟨List.take_prefix _ _, fun room => ?_⟩
    simp only [echoReply4, List.length_take] at large room ⊢
    omega

theorem meaning4_payload {p : List UInt8} {d : Ipv4Datagram}
    (h : FictionetSpec.Ip.ipv4Meaning p = some d) : d.payload = payload4 p := by
  unfold FictionetSpec.Ip.ipv4Meaning at h
  simp only [] at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

theorem take_source4 (p : List UInt8) (n : Nat) (h : 20 ≤ n) :
    source4 (p.take n) = source4 p := by
  simp only [source4, slice, List.drop_take, List.take_take]
  congr 1
  omega

theorem take_destination4 (p : List UInt8) (n : Nat) (h : 20 ≤ n) :
    destination4 (p.take n) = destination4 p := by
  simp only [destination4, slice, List.drop_take, List.take_take]
  congr 1
  omega

/-- Stamping Timestamp options leaves the fixed header, and so the
addresses, as received. -/
theorem stamp_addresses (now : Nat) (me : Option (List UInt8)) (h : List UInt8)
    (long : 20 ≤ h.length) :
    source4 (stampHeader4 now me h) = source4 h ∧
    destination4 (stampHeader4 now me h) = destination4 h := by
  have fixed : (h.take 20).length = 20 := by simp only [List.length_take]; omega
  constructor
  · simp only [source4, slice, stampHeader4]
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp only [List.length_drop]; omega),
      List.drop_take, List.take_take]
    congr 1
  · simp only [destination4, slice, stampHeader4]
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp only [List.length_drop]; omega),
      List.drop_take, List.take_take]
    congr 1

/-- The hypotheses of `icmp4_action_allowed` are what the engine has in hand
when `Receive4.whole` and `Dispatch4.icmp` hand a whole datagram's ICMP
message to ICMP processing: the datagram passed the header, address and
option checks, `spec` is its specific-destination address, and the message is
valid. The datagram's protocol meaning `d` exists and the two agree. -/
theorem received4_whole (cfg : Config) (valid : cfg.Valid) (now : Nat) (p : List UInt8)
    (b : LinkCast) (specific : List UInt8) (ok : WellFormed4 p) (addressed : Addressed4 cfg p b)
    (clean : Clean4 p)
    (spec : SpecDest cfg false (destination4 (header4 p)) (some specific))
    (accepted : ValidIcmp (control4 (stampHeader4 now (some specific) (header4 p)) (payload4 p)
      false (some specific))) :
    ∃ d, FictionetSpec.Ip.ipv4Meaning p = some d ∧
      Received4 cfg (control4 (stampHeader4 now (some specific) (header4 p)) (payload4 p)
        false (some specific)) d specific := by
  obtain ⟨d, opts, meaning, _, _, dst, src⟩ := meaning4 p ok clean.1
  obtain ⟨len, _, ihl, _, _, _⟩ := ok
  have headerLength : 20 ≤ (header4 p).length := by
    simp only [header4, List.length_take]; omega
  obtain ⟨stampedSource, stampedDestination⟩ :=
    stamp_addresses now (some specific) (header4 p) headerLength
  have source : source4 (header4 p) = source4 p := take_source4 p _ (by omega)
  have destination : destination4 (header4 p) = destination4 p :=
    take_destination4 p _ (by omega)
  have sl : (source4 p).length = 4 := by
    simp only [source4, slice, List.length_take, List.length_drop]; omega
  have dl : (destination4 p).length = 4 := by
    simp only [destination4, slice, List.length_take, List.length_drop]; omega
  refine ⟨d, meaning, ?_⟩
  exact {
    valid := valid
    family := rfl
    accepted := accepted
    destined := by
      show destined4 cfg (destination4 (stampHeader4 now (some specific) (header4 p))) = true
      rw [stampedDestination, destination]; exact addressed.1
    source := by
      show validSource4 cfg (source4 (stampHeader4 now (some specific) (header4 p))) = true
      rw [stampedSource, source]; exact addressed.2.1
    sourceLength := by
      show (source4 (stampHeader4 now (some specific) (header4 p))).length = 4
      rw [stampedSource, source]; exact sl
    destinationLength := by
      show (destination4 (stampHeader4 now (some specific) (header4 p))).length = 4
      rw [stampedDestination, destination]; exact dl
    spec := rfl
    specific := by
      show SpecDest cfg false (destination4 (stampHeader4 now (some specific) (header4 p)))
        (some specific)
      rw [stampedDestination]; exact spec
    payload := meaning4_payload meaning
    src := by
      show d.header.src = addr4 (source4 (stampHeader4 now (some specific) (header4 p)))
      rw [stampedSource, source]; exact src
    dst := by
      show d.header.dst = addr4 (destination4 (stampHeader4 now (some specific) (header4 p)))
      rw [stampedDestination, destination]; exact dst }

#print axioms mayReport4_not_forbidden
#print axioms mayReport4_not_suppressed
#print axioms arrival4_link_multicast
#print axioms mayReport6_not_forbidden
#print axioms errorAction4
#print axioms errorAction6
#print axioms congestion_originates_nothing
#print axioms icmp4_action_allowed
#print axioms icmpBad4_discard_allowed
#print axioms received4_whole
#print axioms echo4_reply
#print axioms quotedUpper_chain
#print axioms invokingProtocol_eq
#print axioms icmp6_action_allowed
#print axioms echo6_reply

end IpSpec.Interface
