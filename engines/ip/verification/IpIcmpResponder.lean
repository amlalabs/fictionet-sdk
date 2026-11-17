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
    Icmp4AllowedAction (hostAddresses cfg) (onArrivalNetwork4 cfg) (currentGateway4 s c)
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
      (Icmp4AllowedAction (hostAddresses cfg) (onArrivalNetwork4 cfg) (currentGateway4 s c)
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
            exact invalid ⟨known, fun _ => onNet⟩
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

end IpSpec.Interface
