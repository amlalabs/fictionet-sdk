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
-/

namespace IpSpec.Interface

open FictionetSpec.Ip (byteAt be16 be32 slice natBytes v4Ihl v4TotalLength v4Protocol
  v4FragmentOffset Icmp4Message Icmp6Message)
open FictionetSpec.Ip (Icmp4ErrorForbidden Icmp4Quote Ipv4Arrival v4IsThisNetwork
  v4IsLimitedBroadcast v4IsMulticast v4IsLoopback v4IsClassE)

/-! ## Originating ICMP errors (RFC 1122 3.2.2) -/

/-- How a datagram the engine received looks to the protocol spec's error
rules: its octets, whether it came as a link-layer broadcast, and whether its
destination is an IP broadcast address (`broadcastTo4`). -/
def arrival4 (cfg : Config) (d : List UInt8) (linkBroadcast : Bool) : Ipv4Arrival :=
  ⟨d, linkBroadcast, broadcastTo4 cfg (destination4 d)⟩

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
theorem mayReport4_not_forbidden (cfg : Config) (d : List UInt8) (b : Bool)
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
  grind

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
    (congested : ¬ ∃ result, Transition cfg s m result ∧ result.storage ≤ cfg.stateBudget)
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
through which the Redirect arrived". -/
def onArrivalNetwork4 (cfg : Config) (gateway : BitVec 32) : Prop :=
  ∃ a, cfg.local4 a = true ∧ sameNet4 cfg a (natBytes 4 gateway.toNat) = true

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

end IpSpec.Interface
