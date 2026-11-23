import IpPaths
import IpHostActs

/-!
# The ICMP rules that require sending can all be met (RFC 792, RFC 1122, RFC 1191, RFC 4443)

Each rule here says a node must send something. For each, a concrete message
meets the rule, and doing nothing breaks it.

* Datagram Too Big. A router that discards a datagram with Don't Fragment set
  must return "fragmentation needed and DF set" carrying the next-hop MTU (RFC
  1191 4; `Ipv4DfDiscardReport`). `dfReport_sent` sends it; `dfReport_none_breaks`.
* Reassembly timeout. "If this timeout expires, the partially-reassembled
  datagram MUST be discarded and an ICMP Time Exceeded message sent to the
  source host (if fragment zero has been received)" (RFC 1122 3.3.2;
  `Ipv4ReassemblyTimeoutReport`). `timeoutReport_sent`; `timeoutReport_none_breaks`.
* Timestamp. A host that implements Timestamp "returns a Timestamp Reply to
  every Timestamp message" (RFC 1122 3.2.2.8; `Icmp4AllowedAction`).
  `timestamp_reply_allowed`; `timestamp_discard_not_allowed`.
* ICMPv6 Echo. "Every node MUST implement an ICMPv6 Echo responder function"
  (RFC 4443 4.1; `Icmp6MessageAction`). `echo6_reply_allowed` builds the Echo
  Reply; `echo6_discard_not_allowed` (in `IpHostActs`) shows nothing else will do.
-/

namespace FictionetSpec.Ip
namespace Witness

open Host.Witness (sentAs sentAs_encodes)

/-! ## Datagram Too Big from a router (RFC 1191 4) -/

/-- The 76-octet datagram from 192.0.2.2 to 198.51.100.7 with Don't Fragment
set (`Host.Witness.wire 48 1`). -/
def bigDatagram : Bytes := Host.Witness.wire 48 1

/-- A router at 192.0.2.1 on 192.0.2.0/24. -/
def router : Icmp4ErrorContext :=
  { isRouter := true
    srcIsBroadcast := fun a => a = 0xC00002FF
    host := { ownAddress := (· = 0xC0000201), directedBroadcast := (· = 0xC00002FF),
              memberOf := fun _ => False }
    supportsProtocol := fun _ => false
    arrivalNetwork := fun a => a.toNat / 256 = 0xC00002
    requiredOptionAbsent := fun _ => False }

/-- It arrived by link unicast. -/
def bigArrival : Ipv4Arrival :=
  { octets := bigDatagram, link := .unicast, dstIsBroadcast := false }

/-- Destination Unreachable code 4 with Next-Hop MTU 68, quoting the header and
the first 8 data octets. -/
def fragNeededMessage : Bytes := withChecksum ([3, 4, 0, 0, 0, 0, 0, 68] ++ bigDatagram.take 28) 2

def fragNeededBytes : Bytes :=
  withChecksum [0x45, 0, 0, 56, 0, 9, 0, 0, 64, 1, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10 ++
    fragNeededMessage

def fragNeededOut : Ipv4Datagram := sentAs fragNeededBytes

def fragNeeded : Icmp4Message := .destinationUnreachable 4 (some 68) (bigDatagram.take 28)

theorem fragNeededMessage_encodes : Icmp4Encodes fragNeeded fragNeededMessage := by
  refine ⟨?_, by decide +kernel, by decide +kernel, ?_, ?_, by simp only [fragNeeded]; decide⟩
  · intro e
    cases e <;> simp only [Icmp4HasError, ChecksumVerifies] <;> decide +kernel
  · have : icmp4UnusedOctets (icmpType fragNeededMessage) (icmpCode fragNeededMessage) = [4, 5] := by
      decide +kernel
    rw [this]
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> decide +kernel
  · simp only [fragNeeded]; decide +kernel

theorem fragNeededOut_payload : fragNeededOut.payload = fragNeededMessage := by
  unfold fragNeededOut sentAs; decide +kernel

theorem router_trusted : V4HeaderTrusted bigDatagram := by
  unfold V4HeaderTrusted ChecksumVerifies; decide +kernel

theorem router_not_suppressed : ¬ Icmp4ErrorSuppressed true router.srcIsBroadcast bigArrival := by
  unfold Icmp4ErrorSuppressed Icmp4ErrorForbidden
  simp only [router, bigArrival, v4IsMulticast, v4IsLimitedBroadcast, v4IsThisNetwork, v4IsLoopback,
    v4IsClassE, Bool.false_eq_true, false_or]
  decide +kernel

/-- The router sends the Datagram Too Big RFC 1191 4 requires. -/
theorem dfReport_sent :
    Ipv4DfDiscardReport router bigArrival 68 (some (fragNeededOut, fragNeeded)) := by
  have src : fragNeededOut.header.src = 0xC0000201 := by unfold fragNeededOut sentAs; decide +kernel
  have dst : fragNeededOut.header.dst = 0xC0000202 := by unfold fragNeededOut sentAs; decide +kernel
  have ttl : fragNeededOut.header.ttl = 64 := by unfold fragNeededOut sentAs; decide +kernel
  have opts : fragNeededOut.header.options = [] := by unfold fragNeededOut sentAs; decide +kernel
  refine ⟨Or.inl router_trusted, fun _ h => absurd h (by decide +kernel), router_not_suppressed,
    by unfold router bigArrival bigDatagram; decide +kernel,
    src ▸ rfl, ?_, ?_, ⟨fragNeededBytes, sentAs_encodes (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) opts⟩,
    by unfold fragNeededOut sentAs; decide +kernel, by rw [dst]; decide +kernel,
    fragNeededOut_payload ▸ fragNeededMessage_encodes, ?_, ?_⟩
  · unfold Ipv4HostMaySend
    simp only [src, dst, ttl, router, v4IsThisNetwork, v4IsLimitedBroadcast, v4IsMulticast,
      v4IsLoopback]
    decide +kernel
  · unfold Ipv4Whole fragNeededOut sentAs; decide +kernel
  · refine ⟨by decide +kernel, by decide +kernel, by decide, by decide, _, rfl⟩
  · show Icmp4Quote bigDatagram (bigDatagram.take 28)
    refine ⟨List.take_prefix _ _, by decide +kernel⟩

/-- The router that says nothing breaks the rule: the datagram's header is
trusted and nothing forbids the report. -/
theorem dfReport_none_breaks : ¬ Ipv4DfDiscardReport router bigArrival 68 none := by
  rintro (untrusted | suppressed | dirBcast)
  · exact untrusted router_trusted
  · exact router_not_suppressed suppressed
  · unfold router bigArrival bigDatagram at dirBcast; revert dirBcast; decide +kernel

/-! ## Time Exceeded on a reassembly timeout (RFC 1122 3.3.2) -/

/-- A host at 192.0.2.2. -/
def host2 : Icmp4ErrorContext :=
  { srcIsBroadcast := fun a => a = 0xC00002FF
    host := host4
    supportsProtocol := fun p => p = 17
    arrivalNetwork := fun a => a.toNat / 256 = 0xC00002
    requiredOptionAbsent := fun _ => False }

/-- Fragment zero of a datagram from 192.0.2.1 (`fragment1`, More Fragments set),
whose other fragment never came. -/
def zeroArrival : Ipv4Arrival :=
  { octets := fragment1, link := .unicast, dstIsBroadcast := false }

/-- Time Exceeded code 1, quoting fragment zero's header and its 8 data octets. -/
def timeoutMessage : Bytes := withChecksum ([11, 1, 0, 0, 0, 0, 0, 0] ++ fragment1) 2

def timeoutBytes : Bytes :=
  withChecksum [0x45, 0, 0, 56, 0, 12, 0, 0, 64, 1, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10 ++
    timeoutMessage

def timeoutOut : Ipv4Datagram := sentAs timeoutBytes

def timeoutX : Icmp4Message := .timeExceeded 1 fragment1

theorem timeoutMessage_encodes : Icmp4Encodes timeoutX timeoutMessage := by
  refine ⟨?_, by decide +kernel, by decide +kernel, ?_, ?_, by simp only [timeoutX]; decide⟩
  · intro e
    cases e <;> simp only [Icmp4HasError, ChecksumVerifies] <;> decide +kernel
  · have : icmp4UnusedOctets (icmpType timeoutMessage) (icmpCode timeoutMessage) = [4, 5, 6, 7] := by
      decide +kernel
    rw [this]
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> decide +kernel
  · simp only [timeoutX]; decide +kernel

theorem zero_trusted : V4HeaderTrusted fragment1 := by
  unfold V4HeaderTrusted ChecksumVerifies; decide +kernel

theorem zero_not_suppressed : ¬ Icmp4ErrorSuppressed false host2.srcIsBroadcast zeroArrival := by
  unfold Icmp4ErrorSuppressed Icmp4ErrorForbidden
  simp only [host2, zeroArrival, v4IsMulticast, v4IsLimitedBroadcast, v4IsThisNetwork,
    v4IsLoopback, v4IsClassE, Bool.false_eq_true, false_or]
  decide +kernel

/-- The host sends the Time Exceeded RFC 1122 3.3.2 requires. -/
theorem timeoutReport_sent :
    Ipv4ReassemblyTimeoutReport host2 [zeroArrival] (some (zeroArrival, timeoutOut, timeoutX)) := by
  have src : timeoutOut.header.src = 0xC0000202 := by unfold timeoutOut sentAs; decide +kernel
  have dst : timeoutOut.header.dst = 0xC0000201 := by unfold timeoutOut sentAs; decide +kernel
  have ttl : timeoutOut.header.ttl = 64 := by unfold timeoutOut sentAs; decide +kernel
  have opts : timeoutOut.header.options = [] := by unfold timeoutOut sentAs; decide +kernel
  refine ⟨List.mem_singleton_self _, Or.inl zero_trusted, fun h => absurd h (by decide),
    zero_not_suppressed, by unfold host2 host4 zeroArrival fragment1; decide +kernel,
    src ▸ rfl, ?_, ?_, ⟨timeoutBytes, sentAs_encodes (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) opts⟩,
    by unfold timeoutOut sentAs; decide +kernel, by rw [dst]; decide +kernel, ?_, ?_, ?_⟩
  · unfold Ipv4HostMaySend
    simp only [src, dst, ttl, host2, host4, v4IsThisNetwork, v4IsLimitedBroadcast, v4IsMulticast,
      v4IsLoopback]
    decide +kernel
  · unfold Ipv4Whole timeoutOut sentAs; decide +kernel
  · have : timeoutOut.payload = timeoutMessage := by unfold timeoutOut sentAs; decide +kernel
    rw [this]; exact timeoutMessage_encodes
  · exact ⟨by decide +kernel, by decide +kernel, _, rfl⟩
  · show Icmp4Quote fragment1 fragment1
    exact ⟨List.prefix_refl _, by decide +kernel⟩

/-- The host that says nothing breaks the rule. -/
theorem timeoutReport_none_breaks : ¬ Ipv4ReassemblyTimeoutReport host2 [zeroArrival] none := by
  intro h
  rcases h zeroArrival (List.mem_singleton_self _) zero_trusted
      (by decide +kernel) (by decide +kernel) with suppressed | dirBcast
  · exact zero_not_suppressed suppressed
  · unfold host2 host4 zeroArrival fragment1 at dirBcast; revert dirBcast; decide +kernel

/-! ## Timestamp Reply (RFC 792, RFC 1122 3.2.2.8) -/

/-- A Timestamp from 192.0.2.1 to 192.0.2.2: identifier 1, sequence 1,
originate time 100 ms. -/
def timestampMessage : Bytes :=
  withChecksum [13, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 0] 2

def timestampRequest : Ipv4Datagram :=
  meaningOf (withChecksum [0x45, 0, 0, 40, 0, 11, 0, 0, 64, 1, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10 ++
    timestampMessage)

/-- The reply: received at 1000 ms, sent at 1001 ms. -/
def timestampReplyMessage : Bytes :=
  withChecksum [14, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 100, 0, 0, 3, 0xE8, 0, 0, 3, 0xE9] 2

def timestampReplyBytes : Bytes :=
  withChecksum [0x45, 0, 0, 40, 0, 13, 0, 0, 64, 1, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10 ++
    timestampReplyMessage

def timestampReply : Ipv4Datagram := sentAs timestampReplyBytes

theorem timestampReply_for :
    TimestampReplyFor specific4 (some 1000) (some 1001) 1000 1001 timestampRequest timestampReply := by
  have opts : timestampReply.header.options = [] := by unfold timestampReply sentAs; decide +kernel
  refine ⟨⟨timestampReplyBytes, sentAs_encodes (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) opts⟩, ?_, by unfold timestampReply sentAs; decide +kernel,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, 0, 1, 1, 100, 0, 0, by unfold timestampRequest meaningOf; decide +kernel,
    0x3E8, 0x3E9, by unfold TimestampValue; decide, by unfold TimestampValue; decide, by unfold timestampReply sentAs specific4; decide +kernel,
    ?_, by unfold timestampReply sentAs; decide +kernel, ?_⟩
  · unfold Ipv4Whole timestampReply sentAs; decide +kernel
  · unfold v4IsThisNetwork timestampRequest meaningOf; decide +kernel
  · unfold v4IsThisNetwork timestampReply sentAs; decide +kernel
  · unfold v4IsLoopback timestampReply sentAs; decide +kernel
  · unfold v4IsLimitedBroadcast timestampReply sentAs; decide +kernel
  · unfold v4IsMulticast timestampReply sentAs; decide +kernel
  · unfold v4IsClassE v4IsLimitedBroadcast timestampReply sentAs; decide +kernel
  · intro ms h; cases h; unfold StandardTimestamp; decide
  · intro ms h; cases h; unfold StandardTimestamp; decide
  · unfold ReturnRouteRule
    have : timestampRequest.header.options = [] := by unfold timestampRequest meaningOf; decide +kernel
    rw [this]
    show timestampReply.header.dst = timestampRequest.header.src
    unfold timestampReply timestampRequest sentAs meaningOf; decide +kernel
  · have : timestampReply.payload = timestampReplyMessage := by
      unfold timestampReply sentAs; decide +kernel
    rw [this]
    refine ⟨?_, by decide +kernel, by decide +kernel, ?_, trivial, trivial⟩
    · intro e
      cases e <;> simp only [Icmp4HasError, ChecksumVerifies] <;> decide +kernel
    · intro k hk
      have : icmp4UnusedOctets (icmpType timestampReplyMessage) (icmpCode timestampReplyMessage) = [] := by
        decide +kernel
      rw [this] at hk; cases hk

theorem timestampRequest_payload :
    icmp4Meaning timestampRequest.payload = some (.timestamp 0 1 1 100 0 0) := by
  unfold timestampRequest meaningOf; decide +kernel

/-- A host that implements Timestamp meets the rule by replying. -/
theorem timestamp_reply_allowed (onArrivalNetwork : BitVec 32 → Prop)
    (isCurrentGateway : BitVec 32 → BitVec 32 → Prop) (emtuS : Option Nat)
    (ipEchoRequests : List (BitVec 16 × BitVec 16 × BitVec 32)) :
    Icmp4AllowedAction host4 onArrivalNetwork isCurrentGateway specific4 emtuS (some 1000) (some 1001)
      1000 1001 true ipEchoRequests timestampRequest (.timestamp 0 1 1 100 0 0)
      (.reply timestampReply) := by
  have src : timestampReply.header.src = 0xC0000202 := by unfold timestampReply sentAs; decide +kernel
  have dst : timestampReply.header.dst = 0xC0000201 := by unfold timestampReply sentAs; decide +kernel
  have ttl : timestampReply.header.ttl = 64 := by unfold timestampReply sentAs; decide +kernel
  refine ⟨fun _ => rfl, fun _ => ?_, timestampRequest_payload,
    Or.inl ⟨rfl, _, rfl, ?_, by unfold host4; rw [dst]; decide, timestampReply_for⟩⟩
  · unfold timestampRequest meaningOf specific4; decide +kernel
  · unfold Ipv4HostMaySend
    simp only [src, dst, ttl, host4, v4IsThisNetwork, v4IsLimitedBroadcast, v4IsMulticast, v4IsLoopback]
    decide +kernel

/-- It does not meet it by discarding. -/
theorem timestamp_discard_not_allowed (onArrivalNetwork : BitVec 32 → Prop)
    (isCurrentGateway : BitVec 32 → BitVec 32 → Prop) (emtuS : Option Nat)
    (ipEchoRequests : List (BitVec 16 × BitVec 16 × BitVec 32)) (r t : Option Nat) (rc tc : Nat) :
    ¬ Icmp4AllowedAction host4 onArrivalNetwork isCurrentGateway specific4 emtuS r t rc tc true
      ipEchoRequests timestampRequest (.timestamp 0 1 1 100 0 0) .discard := by
  rintro ⟨-, -, -, ⟨-, out, eq, -⟩ | ⟨-, impl | group | thisNet | forb⟩⟩
  · cases eq
  · cases impl
  · have dst : timestampRequest.header.dst = 0xC0000202 := by
      unfold timestampRequest meaningOf; decide +kernel
    rw [dst] at group
    unfold v4IsLimitedBroadcast v4IsZeroBroadcast v4IsMulticast host4 at group
    simp at group
  · unfold v4IsThisNetwork timestampRequest meaningOf at thisNet
    revert thisNet; decide +kernel
  · have tgt : v4ReplyTarget timestampRequest = 0xC0000201 := by
      unfold v4ReplyTarget timestampRequest meaningOf; decide +kernel
    rw [tgt] at forb
    unfold v4ReplyTargetForbidden v4IsThisNetwork v4IsLoopback v4IsLimitedBroadcast
      v4IsMulticast v4IsClassE host4 at forb
    simp only [v4IsLimitedBroadcast] at forb
    revert forb; decide +kernel

/-! ## ICMPv6 Echo Reply (RFC 4443 4.1, 4.2) -/

/-- The Echo Reply to `echo6`: from `doc6b` to `doc6a`, type 129, the same
identifier, sequence and data. -/
def reply6Message : Bytes :=
  (withChecksum (pseudoHeader6 doc6b doc6a 10 nhIcmpv6 ++ [129, 0, 0, 0, 0, 1, 0, 1, 0x68, 0x69])
    42).drop 40

def reply6 : Bytes :=
  [0x60, 0, 0, 0, 0, 10, 58, 64] ++ natBytes 16 doc6b.toNat ++ natBytes 16 doc6a.toNat ++
    reply6Message

theorem reply6_walk (cfg : Ipv6Config) :
    ipv6Walk cfg reply6 = { exts := [], soft := [], result := .ok (.upper 58 40) } := by
  have pl : v6PayloadLength reply6 = 10 := by decide +kernel
  have nh : v6NextHeader reply6 = 58 := by decide +kernel
  have ppl : v6PacketPayloadLength reply6 = 10 := by decide +kernel
  unfold ipv6Walk
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [pl]; omega)), ppl, nh, pl,
    walkChain.eq_def]
  simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth, nhIcmpv6]

theorem reply6_early (cfg : Ipv6Config) : v6EarlyHbhError cfg reply6 = none := by
  have pl : v6PayloadLength reply6 = 10 := by decide +kernel
  unfold v6EarlyHbhError; simp [pl]

theorem reply6_valid (cfg : Ipv6Config) : Ipv6Valid cfg reply6 := by
  intro e he
  have ppl : v6PacketPayloadLength reply6 = 10 := by decide +kernel
  have len : reply6.length = 50 := by decide +kernel
  have ver : v6Version reply6 = 6 := by decide +kernel
  cases e with
  | truncated => simp only [Ipv6HasError, ppl, len] at he; omega
  | badVersion => exact he.2 ver
  | _ =>
    obtain ⟨-, -, early | ⟨-, soft | ⟨es, err, -⟩⟩⟩ := (hasError_walk rfl).mp he
    · rw [reply6_early] at early; cases early
    · rw [reply6_walk] at soft; simp at soft
    · rw [reply6_walk] at err; cases err

/-- The packet `reply6` means, under every recognition profile. -/
def reply6Packet : Ipv6Packet :=
  { header := { trafficClass := BitVec.ofNat 8 (v6TrafficClass reply6)
                flowLabel := BitVec.ofNat 20 (v6FlowLabel reply6)
                payloadLength := BitVec.ofNat 16 (v6PayloadLength reply6)
                nextHeader := BitVec.ofNat 8 (v6NextHeader reply6)
                hopLimit := BitVec.ofNat 8 (v6HopLimit reply6)
                src := BitVec.ofNat 128 (v6Src reply6)
                dst := BitVec.ofNat 128 (v6Dst reply6) }
    exts := []
    tail := .upper 58 40
    body := slice reply6 40 10 }

theorem reply6_meaning (cfg : Ipv6Config) : ipv6Meaning cfg reply6 = some reply6Packet := by
  unfold ipv6Meaning
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩),
    reply6_walk]
  have ppl : v6PacketPayloadLength reply6 = 10 := by decide +kernel
  simp only [reply6Packet, Ipv6Tail.offset, ppl]

theorem reply6_encodes (cfg : Ipv6Config) : Ipv6Encodes cfg reply6Packet reply6 := by
  refine ⟨reply6_valid cfg, by decide +kernel, reply6_meaning cfg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact absurd (by decide +kernel : v6JumboField reply6 = none) h
  · intro off h; cases h
  · intro e he; cases he
  · intro off h; cases h
  · intro off h; cases h
  · intro e he; cases he

/-- A node whose one unicast address is `doc6b`, with no anycast address. -/
def node6 : Ipv6NodeAddresses :=
  { ownUnicast := (· = doc6b), ownUnicastOnIface := (· = doc6b), ownAnycast := fun _ => False,
    memberOf := fun _ => False }

theorem reply6_echoReplyFor (cfg : Ipv6Config) :
    Icmp6EchoReplyFor cfg node6 doc6a doc6b echo6 reply6 := by
  have src : BitVec.ofNat 128 (v6Src reply6) = doc6b := by decide +kernel
  refine ⟨by unfold v6Unspecified; decide +kernel, by decide +kernel,
    fun _ => by unfold v6Loopback; decide +kernel, 0, 1, 1, [0x68, 0x69], by decide +kernel, ?_⟩
  dsimp only
  refine ⟨⟨reply6Packet, 40, reply6_encodes cfg, ?_, rfl, ?_⟩, by decide +kernel,
    fun h => ?_, fun _ => src⟩
  · unfold Ipv6NodeMaySend
    simp only [reply6Packet, node6, v6Unspecified, v6Loopback, v6MulticastScope]
    decide +kernel
  · rw [src]
    refine ⟨?_, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (intro e; cases e <;> simp only [Icmp6HasError, Icmp6ChecksumVerifies, ChecksumVerifies] <;>
          decide +kernel)
      | (intro h; revert h; decide +kernel)
  · rcases h with mc | any
    · exact absurd mc (by decide +kernel)
    · exact absurd any id

/-- "Every node MUST implement an ICMPv6 Echo responder function" (RFC 4443
4.1): the reply meets the rule. With `echo6_discard_not_allowed`, only a reply
does. -/
theorem echo6_reply_allowed (cfg : Ipv6Config) (recognizesType : Nat → Bool) :
    Icmp6MessageAction cfg recognizesType node6 doc6a doc6b echo6 (.echoRequest 0 1 1 [0x68, 0x69])
      (.reply reply6) :=
  ⟨by decide +kernel, Or.inl ⟨reply6, rfl, reply6_echoReplyFor cfg⟩⟩

end Witness
end FictionetSpec.Ip
