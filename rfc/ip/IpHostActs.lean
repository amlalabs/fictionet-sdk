import IpReassemble4
import IpCodec

/-!
# The host must act: delivery and the Echo server (RFC 1122 3.2.1.3, 3.2.2.6)

* Delivery. `Ipv4HostDelivery` and `Ipv6HostDelivery` allow discarding a
  datagram the host accepts only in the RFC's own exceptions, so the host that
  never delivers breaks them (`neverDeliver4_breaks`). Delivering exactly what
  the host accepts meets both for every datagram (`deliverAccepted4`,
  `deliverAccepted6`).
* Echo. "Every host MUST implement an ICMP Echo server function" (RFC 1122
  3.2.2.6). For a unicast Echo Request (`echoRequest4`), `Icmp4AllowedAction`
  admits no discard (`echo_discard_not_allowed`), and the Echo Reply
  `echoReply4` is an allowed action (`echo_reply_allowed`): the rule can be
  met, and only by answering. For ICMPv6 (RFC 4443 4.1) a node that does
  nothing with a unicast Echo Request breaks the rule too
  (`echo6_discard_not_allowed`).
-/

namespace FictionetSpec.Ip
namespace Witness

open Classical in
/-- Deliver exactly what the host accepts. -/
theorem deliverAccepted4 (cfg : Ipv4HostConfig) (arrivedFromNetwork viaLinkBroadcast : Bool)
    (d : Ipv4Datagram) :
    Ipv4HostDelivery cfg arrivedFromNetwork viaLinkBroadcast d
      (decide (Ipv4HostAccepts cfg arrivedFromNetwork d)) := by
  unfold Ipv4HostDelivery
  by_cases h : Ipv4HostAccepts cfg arrivedFromNetwork d <;> simp [h]

open Classical in
theorem deliverAccepted6 (n : Ipv6NodeAddresses) (arrivedFromNetwork : Bool) (h : Ipv6Header) :
    Ipv6HostDelivery n arrivedFromNetwork h
      (decide (Ipv6DestinedForNode n arrivedFromNetwork h.dst)) := by
  unfold Ipv6HostDelivery
  by_cases d : Ipv6DestinedForNode n arrivedFromNetwork h.dst <;> simp [d]

/-- A host whose one address is 192.0.2.2. -/
def host4 : Ipv4HostConfig :=
  { ownAddress := (· = 0xC0000202), directedBroadcast := fun _ => False, memberOf := fun _ => False }

/-- An Echo Request from 192.0.2.1 to 192.0.2.2: IPv4 header without options,
protocol 1, carrying `echo4`. -/
def echoRequestBytes : Bytes :=
  withChecksum [0x45, 0, 0, 30, 0, 9, 0, 0, 64, 1, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10 ++ echo4

def echoRequest4 : Ipv4Datagram := meaningOf echoRequestBytes

theorem echoRequest_received : ¬ Ipv4MustReject echoRequestBytes ∧
    ipv4Meaning echoRequestBytes = some echoRequest4 :=
  wire_of_plainValid (by decide +kernel) (by decide +kernel)

/-- The host that never delivers discards a datagram addressed to it from the
network, by unicast: the rule forbids that. -/
theorem neverDeliver4_breaks : ¬ Ipv4HostDelivery host4 true false echoRequest4 false := by
  unfold Ipv4HostDelivery
  simp only [Bool.false_eq_true, ↓reduceIte, false_and, or_false, not_not]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold v4IsLoopback echoRequest4 meaningOf; decide +kernel
  · left; show echoRequest4.header.dst = 0xC0000202
    unfold echoRequest4 meaningOf; decide +kernel
  · have src : echoRequest4.header.src = 0xC0000201 := by
      unfold echoRequest4 meaningOf; decide +kernel
    rw [src]
    simp only [Ipv4SourceInvalid, v4IsLimitedBroadcast, v4IsMulticast, v4IsLoopback, v4IsClassE,
      host4]
    decide
  · rintro ⟨o, mem, -⟩
    have : echoRequest4.header.options = [] := by unfold echoRequest4 meaningOf; decide +kernel
    rw [this] at mem; cases mem

/-- The Echo Reply: from 192.0.2.2 to 192.0.2.1, protocol 1, carrying type 0
with the request's identifier, sequence and data. -/
def echoReplyMessage : Bytes := withChecksum [0, 0, 0, 0, 0, 1, 0, 1, 0x68, 0x69] 2

def echoReplyBytes : Bytes :=
  withChecksum [0x45, 0, 0, 30, 0, 10, 0, 0, 64, 1, 0, 0, 192, 0, 2, 2, 192, 0, 2, 1] 10 ++
    echoReplyMessage

/-- The reply as the sender's meaning of its octets. -/
def echoReply4 : Ipv4Datagram :=
  match ipv4Meaning echoReplyBytes true with
  | some d => d
  | none => meaningOf []

theorem echoReply_meaning : ipv4Meaning echoReplyBytes true = some echoReply4 := by
  unfold echoReply4
  have : (ipv4Meaning echoReplyBytes true).isSome = true := by decide +kernel
  cases h : ipv4Meaning echoReplyBytes true with
  | none => rw [h] at this; cases this
  | some d => rfl

theorem echoReply_encodes : Ipv4Encodes echoReply4 echoReplyBytes := by
  refine ⟨plainValid_valid (by decide +kernel) true, by decide +kernel, by decide +kernel, ?_,
    echoReply_meaning⟩
  have : echoReply4.header.options = [] := by unfold echoReply4; decide +kernel
  rw [this]
  intro o ho; cases ho

theorem echoReplyMessage_valid : ∀ e, ¬ Icmp4HasError echoReplyMessage e := by
  intro e
  cases e <;> simp only [Icmp4HasError, ChecksumVerifies] <;> decide +kernel

theorem echoReply_payload : echoReply4.payload = echoReplyMessage := by
  unfold echoReply4; decide +kernel

theorem echoReplyMessage_encodes : Icmp4Encodes (.echoReply 0 1 1 [0x68, 0x69]) echoReplyMessage := by
  refine ⟨echoReplyMessage_valid, by decide +kernel, by decide +kernel, ?_, trivial, trivial⟩
  intro k hk
  have : icmp4UnusedOctets (icmpType echoReplyMessage) (icmpCode echoReplyMessage) = [] := by
    decide +kernel
  rw [this] at hk
  cases hk

theorem echoRequest_payload : icmp4Meaning echoRequest4.payload = some (.echo 0 1 1 [0x68, 0x69]) := by
  unfold echoRequest4 meaningOf; decide +kernel

/-- The specific destination is the request's destination, 192.0.2.2. -/
def specific4 : BitVec 32 := 0xC0000202

/-- The Echo Reply is an allowed action for the unicast Echo Request: the
Echo server rule can be met. -/
theorem echo_reply_allowed (onArrivalNetwork : BitVec 32 → Prop)
    (isCurrentGateway : BitVec 32 → BitVec 32 → Prop) (receivedAt transmittedAt : Option Nat)
    (receivedClock transmittedClock : Nat) (timestampImplemented : Bool)
    (ipEchoRequests : List (BitVec 16 × BitVec 16 × BitVec 32)) :
    Icmp4AllowedAction host4 onArrivalNetwork isCurrentGateway specific4 none receivedAt transmittedAt
      receivedClock transmittedClock timestampImplemented ipEchoRequests echoRequest4
      (.echo 0 1 1 [0x68, 0x69]) (.reply echoReply4) := by
  have dst : echoRequest4.header.dst = 0xC0000202 := by
    unfold echoRequest4 meaningOf; decide +kernel
  have rsrc : echoReply4.header.src = 0xC0000202 := by unfold echoReply4; decide +kernel
  have rdst : echoReply4.header.dst = 0xC0000201 := by unfold echoReply4; decide +kernel
  have rttl : echoReply4.header.ttl = 64 := by unfold echoReply4; decide +kernel
  refine ⟨fun _ => rfl, fun _ => dst.symm, echoRequest_payload,
    Or.inl ⟨echoReply4, rfl, ?_, by unfold host4; rw [rdst]; decide, ?_⟩⟩
  · unfold Ipv4HostMaySend
    simp only [rsrc, rdst, rttl, host4, v4IsThisNetwork, v4IsLimitedBroadcast, v4IsMulticast, v4IsLoopback]
    decide +kernel
  refine ⟨⟨_, echoReply_encodes⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, 0, 1, 1, [0x68, 0x69], [0x68, 0x69],
    echoRequest_payload, ?_, ?_, echoReply_payload ▸ echoReplyMessage_encodes, rfl, ?_⟩
  · unfold Ipv4Whole echoReply4; decide +kernel
  · unfold echoReply4; decide +kernel
  · unfold v4IsThisNetwork echoRequest4 meaningOf; decide +kernel
  · unfold v4IsThisNetwork echoReply4; decide +kernel
  · unfold v4IsLoopback echoReply4; decide +kernel
  · unfold v4IsLimitedBroadcast echoReply4; decide +kernel
  · unfold v4IsMulticast echoReply4; decide +kernel
  · unfold v4IsClassE v4IsLimitedBroadcast echoReply4; decide +kernel
  · unfold echoReply4 specific4; decide +kernel
  · unfold echoReply4; decide +kernel
  · have opts : echoRequest4.header.options = [] := by unfold echoRequest4 meaningOf; decide +kernel
    unfold ReturnRouteRule
    rw [opts]
    show echoReply4.header.dst = echoRequest4.header.src
    unfold echoReply4 echoRequest4 meaningOf; decide +kernel

/-- The host that does nothing with the unicast Echo Request breaks the Echo
server rule: discarding it is not an allowed action. -/
theorem echo_discard_not_allowed (onArrivalNetwork : BitVec 32 → Prop)
    (isCurrentGateway : BitVec 32 → BitVec 32 → Prop) (emtuS : Option Nat)
    (receivedAt transmittedAt : Option Nat) (receivedClock transmittedClock : Nat)
    (timestampImplemented : Bool) (ipEchoRequests : List (BitVec 16 × BitVec 16 × BitVec 32))
    (specific : BitVec 32) :
    ¬ Icmp4AllowedAction host4 onArrivalNetwork isCurrentGateway specific emtuS receivedAt
      transmittedAt receivedClock transmittedClock timestampImplemented ipEchoRequests
      echoRequest4 (.echo 0 1 1 [0x68, 0x69]) .discard := by
  rintro ⟨-, -, -, ⟨out, eq, -⟩ | ⟨-, group | thisNet | forb⟩⟩
  · cases eq
  · have dst : echoRequest4.header.dst = 0xC0000202 := by
      unfold echoRequest4 meaningOf; decide +kernel
    rw [dst] at group
    unfold v4IsLimitedBroadcast v4IsZeroBroadcast v4IsMulticast host4 at group
    simp at group
  · unfold v4IsThisNetwork echoRequest4 meaningOf at thisNet
    revert thisNet; decide +kernel
  · have tgt : v4ReplyTarget echoRequest4 = 0xC0000201 := by
      unfold v4ReplyTarget echoRequest4 meaningOf; decide +kernel
    rw [tgt] at forb
    unfold v4ReplyTargetForbidden v4IsThisNetwork v4IsLoopback v4IsLimitedBroadcast
      v4IsMulticast v4IsClassE host4 at forb
    simp only [v4IsLimitedBroadcast] at forb
    revert forb; decide +kernel

/-- RFC 4443 4.1: "Every node MUST implement an ICMPv6 Echo responder
function". A node that does nothing with a unicast Echo Request from a
specified source breaks `Icmp6MessageAction`: discarding is allowed only for a
multicast or own anycast destination, or an invalid source (4.2). -/
theorem echo6_discard_not_allowed (cfg : Ipv6Config) (recognizesType : Nat → Bool)
    (n : Ipv6NodeAddresses) (notAnycast : ¬ n.ownAnycast doc6b) :
    ¬ Icmp6MessageAction cfg recognizesType n doc6a doc6b echo6 (.echoRequest 0 1 1 [0x68, 0x69])
      .discard := by
  rintro ⟨-, ⟨out, eq, -⟩ | ⟨-, mc | any | uns | srcMc | srcLoop⟩⟩
  · cases eq
  · revert mc; decide +kernel
  · exact notAnycast any
  · revert uns; unfold v6Unspecified; decide +kernel
  · revert srcMc; decide +kernel
  · revert srcLoop; unfold v6Loopback; decide +kernel

end Witness
end FictionetSpec.Ip
