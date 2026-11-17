import IpEchoEncoded4
import IpEchoRebuiltEncoded4

namespace IpSpec.Interface

open FictionetSpec.Ip

/-- A response actually queued by an IPv4 ICMP action is the Echo Reply
constructed from its received message and selected specific destination. -/
theorem icmp4_action_echo_selected (cfg : Config) (queued : Machine) (c : Control)
    (family : c.ipv6 = false) (effect : IcmpEffect) (outgoing : IcmpOutgoing)
    (action : IcmpAction cfg queued c effect) (member : outgoing ∈ effect.outgoing) :
    ∃ source code id sq data, c.specDest = some source ∧
      icmp4Message c.bytes = .echo code id sq data ∧ singleHost4 cfg c.source = true ∧
      outgoing = echoReply4 cfg queued c source id sq data := by
  cases action with
  | echo4 code id sq data source _ message specific replyable =>
    exact ⟨source, code, id, sq, data, specific, message, replyable, by simpa using member⟩
  | error4 =>
    rw [reportReceived_outgoing] at member
    exact absurd member List.not_mem_nil
  | _ =>
    first
      | exact absurd member List.not_mem_nil
      | have impossible : c.ipv6 = true := by assumption
        rw [family] at impossible
        cases impossible

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Select the real Echo action, then join its actual codec output and
emitted datagram to the full protocol EchoReplyFor relation. -/
theorem received4_action_encoded (cfg : Config) (codec : FictionetSpec.Ip.Interface.Codec)
    (queued sending : Machine) (wire : Echo4WireContract cfg codec queued sending)
    (receivedAt : Nat) (p : Bytes) (broadcast : Bool) (specific : Bytes)
    (wellFormed : WellFormed4 p) (addressed : Addressed4 cfg p broadcast) (clean : Clean4 p)
    (chosen : SpecDest cfg false (destination4 (header4 p)) (some specific))
    (accepted : ValidIcmp (control4 (stampHeader4 receivedAt (some specific) (header4 p))
      (payload4 p) false (some specific)))
    (effect : IcmpEffect) (outgoing : IcmpOutgoing) (body bytes : Bytes)
    (action : IcmpAction cfg queued
      (control4 (stampHeader4 receivedAt (some specific) (header4 p)) (payload4 p) false (some specific)) effect)
    (member : outgoing ∈ effect.outgoing) (encoded : encodeIcmp codec outgoing = some body)
    (emits : Emits4 sending (outgoing.request body) bytes) (hop : Bytes) (routes : List Route)
    (route : IcmpRoute cfg sending outgoing hop routes) :
    ∃ request, ipv4Meaning p = some request ∧
      EchoReplyFor (addr4 specific)
        (some (min 65535 (emtuS4 cfg queued outgoing.source outgoing.destination outgoing.tos))) request
        (emittedMeaning4 sending (outgoing.request body) bytes) := by
  let c := control4 (stampHeader4 receivedAt (some specific) (header4 p)) (payload4 p) false (some specific)
  obtain ⟨source, code, id, sq, data, selected, message, replyable, same⟩ :=
    icmp4_action_echo_selected cfg queued c rfl effect outgoing action member
  have sourceSame : source = specific := (Option.some.inj selected).symm
  subst source
  subst outgoing
  have long : 20 ≤ (header4 p).length := by
    have := wellFormed.1
    have := wellFormed.2.2.1
    simp only [header4, List.length_take]
    omega
  have peer : singleHost4 cfg (source4 (header4 p)) = true := by
    change singleHost4 cfg (source4 (stampHeader4 receivedAt (some specific) (header4 p))) = true at replyable
    rwa [(stamp_addresses receivedAt _ _ long).1] at replyable
  exact wire receivedAt p broadcast specific wellFormed addressed clean chosen accepted code id sq data body bytes
    message peer encoded emits hop routes route

#print axioms icmp4_action_echo_selected
#print axioms received4_action_encoded

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- The actual receive/action/codec/emission chain at a reachable engine state
produces an encoded Echo Reply satisfying the protocol's complete contract. -/
theorem Obligations.received4_action_encoded {State : Type} {engine : Engine State}
    (obligations : Obligations engine) (cfg : Config) (state : State)
    (reachable : engine.Reachable cfg state) (queued sending : Machine)
    (receivedAt : Nat) (p : Bytes) (broadcast : Bool) (specific : Bytes)
    (receive : Receive4 cfg (engine.view state) p broadcast queued)
    (wellFormed : WellFormed4 p) (addressed : Addressed4 cfg p broadcast) (clean : Clean4 p)
    (chosen : SpecDest cfg false (destination4 (header4 p)) (some specific))
    (accepted : ValidIcmp (control4 (stampHeader4 receivedAt (some specific) (header4 p))
      (payload4 p) false (some specific)))
    (effect : IcmpEffect) (outgoing : IcmpOutgoing) (body bytes : Bytes)
    (action : IcmpAction cfg queued
      (control4 (stampHeader4 receivedAt (some specific) (header4 p)) (payload4 p) false (some specific)) effect)
    (member : outgoing ∈ effect.outgoing) (encoded : encodeIcmp engine.codec outgoing = some body)
    (emits : Emits4 sending (outgoing.request body) bytes) (hop : Bytes) (routes : List Route)
    (route : IcmpRoute cfg sending outgoing hop routes) :
    ∃ request, ipv4Meaning p = some request ∧
      EchoReplyFor (addr4 specific)
        (some (min 65535 (emtuS4 cfg queued outgoing.source outgoing.destination outgoing.tos))) request
        (emittedMeaning4 sending (outgoing.request body) bytes) := by
  have wire := obligations.echo4_wire_contract_after_receive cfg state reachable queued sending p broadcast receive
  exact IpSpec.Interface.received4_action_encoded cfg engine.codec queued sending wire receivedAt p broadcast specific wellFormed
    addressed clean chosen accepted effect outgoing body bytes action member encoded emits hop routes route

#print axioms Obligations.received4_action_encoded

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Reassembly's actual ICMP action uses the rebuilt request while the zero
fragment supplies its unchanged addresses and source-route semantics. -/
theorem Obligations.rebuilt4_action_encoded {State : Type} {engine : Engine State}
    (obligations : Obligations engine) (cfg : Config) (state : State)
    (reachable : engine.Reachable cfg state) (queued sending : Machine)
    (p : Bytes) (broadcast : Bool) (receive : Receive4 cfg (engine.view state) p broadcast queued)
    (receivedAt : Nat) (p0 : Bytes) (zeroBroadcast : Bool) (specific : Bytes)
    (wellFormed : WellFormed4 p0) (addressed : Addressed4 cfg p0 zeroBroadcast) (clean : Clean4 p0)
    (n ecn : Nat) (payload : Bytes) (length : payload.length = n)
    (sized : v4Ihl p0 * 4 + n ≤ 65535) (codeBound : ecn < 4)
    (chosen : SpecDest cfg false (destination4 (reassembledEcn4 (header4 p0) n ecn)) (some specific))
    (accepted : ValidIcmp (control4 (stampHeader4 receivedAt (some specific)
      (reassembledEcn4 (header4 p0) n ecn)) payload true (some specific)))
    (effect : IcmpEffect) (outgoing : IcmpOutgoing) (body bytes : Bytes)
    (action : IcmpAction cfg queued
      (control4 (stampHeader4 receivedAt (some specific) (reassembledEcn4 (header4 p0) n ecn))
        payload true (some specific)) effect)
    (member : outgoing ∈ effect.outgoing) (encoded : encodeIcmp engine.codec outgoing = some body)
    (emits : Emits4 sending (outgoing.request body) bytes) (hop : Bytes) (routes : List Route)
    (route : IcmpRoute cfg sending outgoing hop routes) :
    ipv4Meaning (reassembledEcn4 (header4 p0) n ecn ++ payload) =
        some (Reassembly4.rebuilt p0 n ecn payload) ∧
      EchoReplyFor (addr4 specific)
        (some (min 65535 (emtuS4 cfg queued outgoing.source outgoing.destination outgoing.tos)))
        (Reassembly4.rebuilt p0 n ecn payload)
        (emittedMeaning4 sending (outgoing.request body) bytes) := by
  let h := reassembledEcn4 (header4 p0) n ecn
  let c := control4 (stampHeader4 receivedAt (some specific) h) payload true (some specific)
  obtain ⟨source, code, id, sq, data, selected, message, replyable, same⟩ :=
    icmp4_action_echo_selected cfg queued c rfl effect outgoing action member
  have sourceSame : source = specific := (Option.some.inj selected).symm
  subst source
  subst outgoing
  have long : 20 ≤ h.length := by
    have := wellFormed.1
    have := wellFormed.2.2.1
    simp only [h, reassembledEcn4, reassembled4, List.length_set, header4, List.length_take]
    omega
  have peer : singleHost4 cfg (source4 h) = true := by
    change singleHost4 cfg (source4 (stampHeader4 receivedAt (some specific) h)) = true at replyable
    rwa [(stamp_addresses receivedAt _ _ long).1] at replyable
  have wire := obligations.rebuilt_echo4_wire_contract_after_receive cfg state reachable queued sending p broadcast
    receive
  exact wire receivedAt p0 zeroBroadcast specific wellFormed addressed clean n ecn payload length sized codeBound
    chosen accepted code id sq data body bytes message peer encoded emits hop routes route

#print axioms Obligations.rebuilt4_action_encoded

end IpSpec.Interface
